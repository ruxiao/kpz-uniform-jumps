import JumpUniformTheorem
import JumpActualTiltMoment
import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open Classical MeasureTheory Set Filter Topology LPP LPP.Shape LPP.Landscape
  LPP.Directional LPP.Stationary LPP.Profile
open scoped ENNReal
namespace KpzJumpAudit.FiniteLPP

/-- The increment from position i to i + L on layer t, as a slope process. -/
def spaceInc (F : UniformBusemannFamily) (t i : ℤ) (L : ℕ) (ω : Environment) (d : ℝ) : ℝ :=
  F.slopeRight d ω (-(site (i+L) t)) (-(site i t))

def spaceCount (F : UniformBusemannFamily) (t i : ℤ) (L : ℕ) (a b : ℝ) (ω : Environment) : ℝ :=
  ((jumpPoints (spaceInc F t i L ω) a b).ncard : ℝ)

theorem spaceInc_measurable (F : UniformBusemannFamily) (t i : ℤ) (L : ℕ) (d : ℝ) :
    Measurable (fun ω => spaceInc F t i L ω d) := by
  have hm : Measurable (F.slopeRight d) :=
    (F.pairVersion_measurable false).comp (measurable_id.prodMk measurable_const)
  exact (measurable_pi_apply _).comp ((measurable_pi_apply _).comp hm)

theorem spaceCount_integrable (F : UniformBusemannFamily) (t i : ℤ) (L : ℕ)
    {a b : ℝ} (hab : a ≤ b) : Integrable (spaceCount F t i L a b) (iid uniformWeights) := by
  have h := F.slopeRight_jump_moment hab 1 zero_le_one (by norm_num)
    (-(site (i+L) t)) (-(site i t))
  simp only [Real.rpow_one] at h
  exact h

/-- All spatial lengths and all translates share a single moment constant. -/
theorem spaceInc_compact_moment (a b : ℝ) (hab : a ≤ b) :
    ∃ C : ℝ, 0 < C ∧ ∀ F : UniformBusemannFamily, ∀ d ∈ Icc a b,
      ∀ (t i : ℤ) (L : ℕ), 0 < L → ∀ r : ℝ, 1 ≤ r →
      eLpNorm (fun ω => spaceInc F t i L ω d - d * L) (ENNReal.ofReal r)
        (iid uniformWeights) ≤ ENNReal.ofReal (C * r * Real.sqrt L) := by
  obtain ⟨C,hC,hh⟩ := uniform_stationary_profile_compact a b hab
  refine ⟨C,hC,?_⟩
  intro F d hd t i L hL r hr
  obtain ⟨ν,B,hν,_,hrep,hlim,hmax,_⟩ := hh d hd
  have hv := uniform_contact_interior d
  have hdir : BusemannLimit uniformWeights (uniformContact d) (F.slopeRight d) :=
    F.pairVersion_limit false d
  let X := fun (j : ℤ) (ω : Environment) => H t (actualTiltState B ω) j - d * (j:ℝ)
  have he : (fun ω => spaceInc F t i L ω d - d * L) =ᵐ[iid uniformWeights]
      X (i+L) - X i := by
    filter_upwards [hdir.unique hlim hv, actual_busemann_cocycle hv hlim] with ω heq hc
    have h := hc (-(site (i+L) t)) (-(site i t)) 0
    simp only [spaceInc, heq, Pi.sub_apply, X, H, increment, height, actualTiltState,
      Int.cast_add, Int.cast_natCast]
    linarith only [h]
  rw [eLpNorm_congr_ae he]
  exact actual_tilt_increment_moment hν hrep hmax (slope_label LPP.uniform_conditionB d) t r hr i L hL

theorem space_exp_tail {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {f : Ω → ℝ} {r S : ℝ} (hr : 1 ≤ r) (hS : 0 < S)
    (hf : eLpNorm f (ENNReal.ofReal r) μ ≤ ENNReal.ofReal S) :
    μ.real {ω | Real.exp 1 * S ≤ |f ω|} ≤ Real.exp (-r) := by
  let T := Real.exp 1 * S
  have ht : 0 < T := by unfold T; positivity
  have hr₀ := zero_lt_one.trans_le hr
  have h := meas_ge_le_mul_pow_eLpNorm_eNorm μ (f := f)
    (ENNReal.ofReal_pos.mpr hr₀).ne' ENNReal.ofReal_ne_top
    (ENNReal.ofReal_pos.mpr ht).ne' (fun he => (ENNReal.ofReal_ne_top he).elim)
  rw [ENNReal.toReal_ofReal hr₀.le, ← ENNReal.mul_rpow_of_nonneg _ _ hr₀.le] at h
  have hv := h.trans (ENNReal.rpow_le_rpow (mul_le_mul_right hf _) hr₀.le)
  rw [mul_comm (ENNReal.ofReal T)⁻¹,← div_eq_mul_inv,← ENNReal.ofReal_div_of_pos ht,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) hr₀.le] at hv
  have hh : S / T = Real.exp (-1) := by
    unfold T
    rw [Real.exp_neg]
    field_simp
  rw [hh, ← Real.exp_mul, neg_one_mul] at hv
  refine (measureReal_mono ?_ (measure_ne_top μ _)).trans
    (ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le hv)
  intro ω hω
  rw [mem_ofPred, Real.eNorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal hω

/-- The probability that a long spatial increment fails to distinguish two slopes. -/
theorem space_no_change {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (f : Ω → ℝ → ℝ) {x y r S l : ℝ}
    (hr : 1 ≤ r) (hS : 0 < S) (hxy : 2 * Real.exp 1 * S ≤ (y-x)*l)
    (hx : eLpNorm (fun ω => f ω x - x*l) (ENNReal.ofReal r) μ ≤ ENNReal.ofReal S)
    (hy : eLpNorm (fun ω => f ω y - y*l) (ENNReal.ofReal r) μ ≤ ENNReal.ofReal S) :
    μ.real {ω | f ω x = f ω y} ≤ 2 * Real.exp (-r) := by
  let A := fun d => {ω | Real.exp 1 * S ≤ |f ω d - d*l|}
  have hsub : {ω | f ω x = f ω y} ⊆ A x ∪ A y := by
    intro ω he
    change f ω x = f ω y at he
    by_contra h
    change ¬ (Real.exp 1 * S ≤ |f ω x - x*l| ∨ Real.exp 1 * S ≤ |f ω y - y*l|) at h
    push Not at h
    linarith only [hxy, he, (abs_lt.mp h.1).2, (abs_lt.mp h.2).1]
  rw [two_mul]
  exact (measureReal_mono hsub (measure_ne_top μ _)).trans
    ((measureReal_union_le _ _).trans
      (add_le_add (space_exp_tail μ hr hS hx) (space_exp_tail μ hr hS hy)))

#print axioms spaceInc_compact_moment
#print axioms space_no_change
end KpzJumpAudit.FiniteLPP

