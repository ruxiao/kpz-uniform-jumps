module

public import LPP.Tube.JensenSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# From exponential moments to endpoint displacement, p. 47

Integrate the tangent line to the exponential at the logarithm of the
given moment bound. The expected endpoint score is minus the endpoint
cost. Taking a common coefficient for the number of slabs and the
normalized cost gives the required estimate.
-/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped ENNReal

namespace LPP.Tube
open LowerTail Shape

private theorem integral_le_log_of_exp_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} {K : ℝ} (hi : Integrable X P)
    (hK : 0 < K) (hb : (∫⁻ ω, ENNReal.ofReal (Real.exp (X ω)) ∂P) ≤ ENNReal.ofReal K) :
    (∫ ω, X ω ∂P) ≤ Real.log K := by
  have hpos : 0 ≤ᵐ[P] fun ω => Real.exp (X ω) := .of_forall fun _ => (Real.exp_pos _).le
  have he : Integrable (fun ω => Real.exp (X ω)) P :=
    ⟨(Real.continuous_exp.measurable.comp_aemeasurable hi.aemeasurable).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hpos).mpr (hb.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal he hpos] at hb
  have h : (∫ ω, (X ω - Real.log K + 1) * K ∂P) ≤ K := by
    refine le_trans (integral_mono (((hi.sub (integrable_const _)).add
      (integrable_const _)).mul_const _) he ?_) ((ENNReal.ofReal_le_ofReal_iff hK.le).mp hb)
    intro ω
    refine (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) hK.le).trans_eq ?_
    rw [Real.exp_sub, Real.exp_log hK, div_mul_cancel₀ _ hK.ne']
  have hs : Integrable (fun ω => X ω - Real.log K) P := hi.sub (integrable_const _)
  rw [integral_mul_const, integral_add hs (integrable_const _),
    integral_sub hi (integrable_const _), integral_const, integral_const, probReal_univ,
    one_smul, one_smul] at h
  exact le_of_sub_nonpos (by linarith only [le_of_mul_le_mul_right (h.trans_eq (one_mul K).symm) hK])

def jensenConstant (θ δ C : ℝ) : ℝ := max θ (Real.log C) / δ

theorem jensenConstant_pos {θ δ : ℝ} (hθ : 0 < θ) (hδ : 0 < δ) (C : ℝ) :
    0 < jensenConstant θ δ C :=
  div_pos (hθ.trans_le (le_max_left _ _)) hδ

/-- The endpoint bound before passage to the limit in the number of slabs. -/
theorem jensen_endpoint {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {p A θ δ C : ℝ} {m : ℤ} {k w : ℕ}
    (hμ : ConditionB μ) (hp : (∫ x, x ∂μ) < p) (hm : 0 < m) (hk : 0 < k) (hw : 0 < w)
    (hA : costScale μ p hm ≤ A) (hδ : 0 < δ) (hC : 1 ≤ C)
    (hexp : ∀ j : ℕ, (∫⁻ ω, ENNReal.ofReal (Real.exp
      (θ / A * endpointValue ω p (price μ p) (mul_pos (Int.natCast_pos.mpr hk) hm)
        (Int.natCast_nonneg j) + δ * |(j:ℝ) - k*(firstMin μ p hm : ℝ)| / w)) ∂iid μ) ≤
        ENNReal.ofReal (C^k)) (j : ℕ) :
    |(j:ℝ) - k*(firstMin μ p hm : ℝ)| ≤ jensenConstant θ δ C * w *
      ((k:ℝ) + endpointCost μ p (mul_pos (Int.natCast_pos.mpr hk) hm) j / A) := by
  have hkm := mul_pos (Int.natCast_pos.mpr hk) hm
  have ha := (costScale_pos hμ hp hm).trans_le hA
  have hw' : 0 < (w : ℝ) := by exact_mod_cast hw
  let d := |(j:ℝ) - k*(firstMin μ p hm : ℝ)|
  have hi := (integrable_endpoint hμ p (price μ p) hkm (Int.natCast_nonneg j)).const_mul (θ/A)
  have h := integral_le_log_of_exp_bound
    (hi.add (integrable_const (δ * d / w))) (pow_pos (zero_lt_one.trans_le hC) k) (hexp j)
  rw [integral_add' hi (integrable_const _), integral_const_mul, integral_const, probReal_univ,
    one_smul, Real.log_pow] at h
  have h₁ : δ * d / w ≤ θ * (endpointCost μ p hkm j / A) + Real.log C * k := by
    unfold endpointCost cost
    simp only [div_eq_mul_inv] at h ⊢
    linarith only [h]
  have h₂ : δ * d / w ≤ max θ (Real.log C) * (k + endpointCost μ p hkm j / A) := by
    rw [mul_add, add_comm]
    exact h₁.trans (add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (div_nonneg (endpointCost_nonneg hμ hp hkm j) ha.le))
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg k)))
  apply le_of_mul_le_mul_left _ hδ
  exact ((div_le_iff₀ hw').mp h₂).trans_eq (by unfold jensenConstant; field_simp)

end LPP.Tube
