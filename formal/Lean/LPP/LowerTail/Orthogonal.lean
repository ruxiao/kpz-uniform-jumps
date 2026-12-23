module

public import LPP.LowerTail.Marks
public import LPP.LowerTail.SteinKernel
import Mathlib.Tactic.Linarith

/-! # Orthogonality of the marked scores on antidiagonals, p. 40 -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set

namespace LPP.LowerTail

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p q : ℝ} {m : ℤ}
  {ω : Site → ℝ} {z v : Site} {E : Finset ℤ}

def marked (μ : Measure ℝ) [IsProbabilityMeasure μ] (p q : ℝ)
    (m : ℤ) (E : Finset ℤ) (z : Site) (ω : Site → ℝ) :=
  mark p q m E z ω * (2 * cdf μ (ω z) - 1)

theorem measurable_marked (hμ : ConditionB μ) (p q : ℝ) (m : ℤ) (E : Finset ℤ) (z : Site) :
    Measurable (marked μ p q m E z) :=
  (measurable_mark _ _ _ _ _).mul
    ((measurable_const.mul (hμ.continuous_cdf.measurable.comp
      (measurable_pi_apply z))).sub measurable_const)

theorem abs_marked_le (μ : Measure ℝ) [IsProbabilityMeasure μ] (p q : ℝ) (m : ℤ)
    (E : Finset ℤ) (z : Site) (ω : Site → ℝ) :
    |marked μ p q m E z ω| ≤ mark p q m E z ω := by
  rw [marked, abs_mul, abs_of_nonneg (mark_mem _ _ _ _ _ _).1]
  exact mul_le_of_le_one_right (mark_mem _ _ _ _ _ _).1 (abs_le.mpr
    ⟨by linarith [cdf_nonneg μ (ω z)], by linarith [cdf_le_one μ (ω z)]⟩)

theorem integrable_marked (hμ : ConditionB μ) (p q : ℝ) (m : ℤ) (E : Finset ℤ) (z : Site) :
    Integrable (marked μ p q m E z) (iid μ) := by
  refine Integrable.of_bound (measurable_marked hμ p q m E z).aestronglyMeasurable 1 ?_
  filter_upwards with ω
  rw [Real.norm_eq_abs]
  exact (abs_marked_le ..).trans (mark_mem ..).2

theorem integrable_marked_mul (hμ : ConditionB μ) (p q : ℝ) (m : ℤ)
    (E : Finset ℤ) (v z : Site) :
    Integrable (fun ω => marked μ p q m E v ω * marked μ p q m E z ω) (iid μ) := by
  refine Integrable.of_bound ((measurable_marked hμ p q m E v).mul
    (measurable_marked hμ p q m E z)).aestronglyMeasurable 1 ?_
  filter_upwards with ω
  rw [Real.norm_eq_abs, abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _)
    ((abs_marked_le μ p q m E z ω).trans (mark_mem ..).2)).trans
      ((abs_marked_le ..).trans (mark_mem ..).2)

theorem integral_resample (μ : Measure ℝ) [IsProbabilityMeasure μ] (v : Site)
    {f : (Site → ℝ) → ℝ} (hi : Integrable f (iid μ)) :
    (∫ ω, f ω ∂iid μ) = ∫ ω, ∫ a, f (resample v (ω,a)) ∂μ ∂iid μ := by
  have hr := resample_preserving μ v
  have he := integral_map (μ := (iid μ).prod μ) (f := f) hr.measurable.aemeasurable
    (by rw [hr.map_eq]; exact hi.aestronglyMeasurable)
  have hc := (hr.integrable_comp hi.aestronglyMeasurable).mpr hi
  rw [hr.map_eq] at he
  exact he.trans (integral_prod _ hc)

theorem marked_mean (hμ : ConditionB μ) (p q : ℝ) (m : ℤ) (E : Finset ℤ) (z : Site) :
    (∫ ω, marked μ p q m E z ω ∂iid μ) = 0 := by
  rw [integral_resample μ z (integrable_marked hμ p q m E z)]
  have hv (ω : Site → ℝ) (a : ℝ) : resample z (ω,a) z = a := Function.update_self ..
  simp only [marked, mark_resample _ _ _ _ le_rfl, hv, integral_const_mul,
    hμ.integral_cdf_centered, mul_zero, integral_zero]

private theorem marked_orthogonal_of_le (hμ : ConditionB μ) (p q : ℝ) (m : ℤ)
    (E : Finset ℤ) (hd : v ≠ z) (hl : layer v ≤ layer z) :
    (∫ ω, marked μ p q m E v ω * marked μ p q m E z ω ∂iid μ) = 0 := by
  rw [integral_resample μ v (integrable_marked_mul hμ p q m E v z)]
  have hv (ω : Site → ℝ) (a : ℝ) : resample v (ω,a) v = a := Function.update_self ..
  have hz (ω : Site → ℝ) (a : ℝ) : resample v (ω,a) z = ω z :=
    Function.update_of_ne hd.symm _ _
  simp only [marked, mark_resample _ _ _ _ hl, mark_resample _ _ _ _ le_rfl, hv, hz,
    integral_mul_const, integral_const_mul, hμ.integral_cdf_centered,
    mul_zero, zero_mul, integral_zero]

theorem marked_orthogonal (hμ : ConditionB μ) (p q : ℝ) (m : ℤ)
    (E : Finset ℤ) (hd : v ≠ z) :
    (∫ ω, marked μ p q m E v ω * marked μ p q m E z ω ∂iid μ) = 0 := by
  rcases le_total (layer v) (layer z) with hl | hl
  · exact marked_orthogonal_of_le hμ p q m E hd hl
  · simp_rw [mul_comm (marked μ p q m E v _)]
    exact marked_orthogonal_of_le hμ p q m E hd.symm hl

end LPP.LowerTail
