module

public import LPP.Stationary.ExponentialTest
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Horizontal exponential moments, p. 34

Proved conditional on the one-step increment test. Fatou's lemma removes
the upper cutoff in the tangent construction. The resulting centered
bound agrees with the moment generating function of the sum of `k`
independent exponentials with mean `P`.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace LPP.Stationary.IncrementTest

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : ℕ → Ω → ℝ} {P θ : ℝ}

/-- Proved under the increment test, for the full interval `θ < 1`. -/
theorem uncentered_mgf (h : IncrementTest μ X P) (k : ℕ) (hθ : θ < 1) :
    Integrable (fun ω => Real.exp (θ / P * X k ω)) μ ∧
      (∫ ω, Real.exp (θ / P * X k ω) ∂μ) ≤ (1 - θ)⁻¹ ^ k := by
  let Y (ω : Ω) := Real.exp (θ / P * X k ω)
  let F (N : ℕ) (ω : Ω) := tangentExp N (θ / P * X k ω)
  have hi (N) : Integrable (F N) μ := integrable_tangentExp (h.integrable k) N _
  have hlim (ω : Ω) :
      liminf (fun N => ENNReal.ofReal (F N ω)) atTop = ENNReal.ofReal (Y ω) := by
    apply Tendsto.liminf_eq
    apply tendsto_const_nhds.congr'
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop (θ / P * X k ω))] with N hN
    simp only [F, tangentExp_eq hN, Y]
  have hbound : (∫⁻ ω, ENNReal.ofReal (Y ω) ∂μ) ≤ ENNReal.ofReal ((1 - θ)⁻¹ ^ k) := by
    simp_rw [← hlim]
    apply (lintegral_liminf_le' (u := atTop) (f := fun N ω => ENNReal.ofReal (F N ω))
      (fun N => (hi N).aemeasurable.ennreal_ofReal)).trans
    refine liminf_le_of_le (by isBoundedDefault) ?_
    intro b hb
    obtain ⟨N,hN⟩ := hb.exists
    refine hN.trans ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hi N)
      (.of_forall fun _ => tangentExp_nonneg _ _)]
    exact ENNReal.ofReal_le_ofReal (h.truncated_mgf k N hθ)
  have hpos : 0 ≤ᵐ[μ] Y := .of_forall fun _ => (Real.exp_pos _).le
  have hY : Integrable Y μ := by
    refine ⟨(Real.continuous_exp.measurable.comp_aemeasurable
      ((h.integrable k).const_mul (θ / P)).aemeasurable).aestronglyMeasurable, ?_⟩
    exact (hasFiniteIntegral_iff_ofReal hpos).mpr (hbound.trans_lt ENNReal.ofReal_lt_top)
  rw [← ofReal_integral_eq_lintegral_ofReal hY hpos] at hbound
  exact ⟨hY, (ENNReal.ofReal_le_ofReal_iff
    (pow_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hθ.le)) _)).mp hbound⟩

/-- Proved under the increment test. The right side is the exact centered
exponential comparison on p. 34. -/
theorem mgf_ratio (h : IncrementTest μ X P) (k : ℕ) (hθ : θ < 1) :
    Integrable (fun ω => Real.exp (θ * (X k ω - P * k) / P)) μ ∧
      (∫ ω, Real.exp (θ * (X k ω - P * k) / P) ∂μ) ≤
        (Real.exp (-θ) / (1 - θ)) ^ k := by
  have hP := h.positive
  have he : (fun ω => Real.exp (θ * (X k ω - P * k) / P)) =
      (fun ω => Real.exp (-θ) ^ k * Real.exp (θ / P * X k ω)) := by
    funext ω
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    field_simp
    ring
  obtain ⟨hi,hb⟩ := h.uncentered_mgf k hθ
  rw [he]
  refine ⟨hi.const_mul _, ?_⟩
  rw [integral_const_mul, div_eq_mul_inv (Real.exp (-θ)), mul_pow]
  exact mul_le_mul_of_nonneg_left hb (pow_nonneg (Real.exp_pos _).le _)

private theorem ratio_bound (hθ : |θ| ≤ 1 / 2) :
    Real.exp (-θ) / (1 - θ) ≤ Real.exp (2 * θ ^ 2) := by
  have hu := (abs_le.mp hθ).2
  have hp : 0 < 1 - θ := by linarith
  have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at hl
  rw [← Real.log_le_log_iff (div_pos (Real.exp_pos _) hp) (Real.exp_pos _),
    Real.log_div (Real.exp_pos _).ne' hp.ne', Real.log_exp, Real.log_exp]
  calc
    _ ≤ -θ + ((1 - θ)⁻¹ - 1) := by linarith
    _ = θ ^ 2 / (1 - θ) := by field_simp; ring
    _ ≤ _ := by
      rw [div_le_iff₀ hp]
      nlinarith [mul_nonneg (sq_nonneg θ) (sub_nonneg.mpr hu)]

/-- Proved under the increment test. This gives the uniform horizontal
moment estimate before conversion to an `Lʳ` bound. -/
theorem mgf (h : IncrementTest μ X P) (k : ℕ) {θ : ℝ} (hθ : |θ| ≤ 1 / 2) :
    Integrable (fun ω => Real.exp (θ * (X k ω - P * k) / P)) μ ∧
      (∫ ω, Real.exp (θ * (X k ω - P * k) / P) ∂μ) ≤ Real.exp (2 * k * θ ^ 2) := by
  have ht : θ < 1 := by linarith [(abs_le.mp hθ).2]
  obtain ⟨hi,hb⟩ := h.mgf_ratio k ht
  refine ⟨hi,hb.trans ?_⟩
  rw [show 2 * (k : ℝ) * θ ^ 2 = (k : ℝ) * (2 * θ ^ 2) by ring, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (div_nonneg (Real.exp_pos _).le (sub_nonneg.mpr ht.le)) (ratio_bound hθ) k

end LPP.Stationary.IncrementTest
