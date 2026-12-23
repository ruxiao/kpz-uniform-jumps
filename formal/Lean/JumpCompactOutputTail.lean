import JumpGeneralInputBarrier

set_option maxHeartbeats 1000000
noncomputable section
open MeasureTheory Set Real LPP.Stationary LPP.Directional
open scoped ENNReal
namespace KpzJumpAudit.FiniteLPP

/-- A single maximal moment estimate bounds the oscillation of the
stationary output window on the true spatial scale. -/
theorem stationary_output_osc_tail_uniform (B D : ℝ) (hB : 0<B) (hD : 0<D) :
    ∃ c : ℝ,0<c ∧ ∀ (ν : ProbabilityMeasure State) (p q : ℝ),
    (∀ (x : LPP.Site) (r : ℝ),1≤r→∀ k : ℕ,
      eLpNorm (centeredMax p q x (1,-1) k) (ENNReal.ofReal r) (ν:Measure State)≤
        ENNReal.ofReal (B*r*√(k:ℝ))) → ∀ (x : LPP.Site) (W : ℕ) (A z : ℝ),
      0<W → √(W:ℝ)≤D*A → 1≤z →
      (ν:Measure State).real {s | z*A < centeredMax p q x (1,-1) W s}≤exp 1*exp (-c*√z) := by
  let c := Real.exp (-1)/(B*D)
  have hc : 0<c := by unfold c;positivity
  refine ⟨c,hc,?_⟩
  intro ν p q h x W A z hW hWA hz
  have hw : 0<(W:ℝ) := by exact_mod_cast hW
  have hA : 0<A := pos_of_mul_pos_right ((sqrt_pos.mpr hw).trans_le hWA) hD.le
  have hz1 : 0<z := zero_lt_one.trans_le hz
  have hsq : √z≤z := Real.sqrt_le_iff.mpr ⟨hz1.le,by nlinarith only [mul_nonneg hz1.le (show 0≤z-1 by linarith)]⟩
  have hr : 0≤c*√z := by positivity
  have hn : 1≤c*√z → eLpNorm (centeredMax p q x (1,-1) W)
      (ENNReal.ofReal (c*√z)) (ν:Measure State)≤ENNReal.ofReal (exp (-1)*(z*A)) := by
    intro hr' 
    refine (h x _ hr' W).trans (ENNReal.ofReal_le_ofReal ?_)
    have he : B*c*D=exp (-1) := by unfold c;field_simp
    calc
      B*(c*√z)*√(W:ℝ)≤B*(c*√z)*(D*A) :=
        mul_le_mul_of_nonneg_left hWA (by positivity)
      _=(B*c*D)*√z*A := by ring
      _=exp (-1)*√z*A := by rw [he]
      _≤exp (-1)*(z*A) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsq hA.le) (exp_pos _).le
  have H := probability_le_of_eLpNorm (μ:=(ν:Measure State)) (r:=c*√z)
    (f:=centeredMax p q x (1,-1) W) (show 0<z*A by positivity) hn
  rw [←exp_add]
  convert H using 1 <;> ring

#print axioms stationary_output_osc_tail_uniform
end KpzJumpAudit.FiniteLPP
