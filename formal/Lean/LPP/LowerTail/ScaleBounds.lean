module

public import LPP.LowerTail.StartMax
public import LPP.LowerTail.MedianCross
public import LPP.LowerTail.MassScale
import Mathlib.Tactic.Linarith

/-! # The three scale inequalities (3.7), Proposition 3.3 -/

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace LPP.LowerTail

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {m r : ℤ} {p : ℝ}

def shortCost : ℝ := crossingCost 128 200000001

theorem shortCost_one : 1 ≤ shortCost := by
  norm_num [shortCost,crossingCost]

theorem shortCost_nonneg : 0 ≤ shortCost := zero_le_one.trans shortCost_one

theorem short_median_cost (hμ : ConditionB μ) (hp : (∫ t, t ∂μ) < p)
    (hm : 0 < m) (hr : 0 < r) (hrm : r < m) :
    endpointCost μ p hr (freeMedian μ p hr) ≤ shortCost * costScale μ p hm := by
  have hw : 0 < width μ p hm := widthAt_pos hμ hp le_rfl
  exact cost_of_crossing hμ hp hm hr (by omega)
    (K := 200000001) (Nat.mul_lt_mul_of_pos_right (by decide) hw)
    (by norm_num : (0:ℝ) ≤ 128) (short_median_cross hμ hp hm hr hrm)

theorem short_scale_le (hμ : ConditionB μ) (hp : (∫ t, t ∂μ) < p)
    (hm : 0 < m) (hr : 0 < r) (hrm : r ≤ m) :
    costScale μ p hr ≤ (shortCost+2) * costScale μ p hm := by
  rcases hrm.eq_or_lt with rfl | h
  · exact le_mul_of_one_le_left (costScale_pos hμ hp hr).le (by linarith [shortCost_one])
  have hmin := (minCost_le hμ hp hr _).trans (short_median_cost hμ hp hm hr h)
  have hd := freeAbsMean_le_twice_scale hμ hp hr hm h.le
  rw [costScale, add_mul]
  exact add_le_add hmin hd

/-- Formula (3.7) uniformly over the entire compact interval of labels. -/
theorem scale_bounds (hμ : ConditionB μ) {p₀ p₁ : ℝ} (hp₀ : (∫ t, t ∂μ) < p₀)
    (hI : p₀ ≤ p₁) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ p ∈ Icc p₀ p₁, ∀ {m r : ℤ} (hm : 0 < m)
      (hr : 0 < r), r ≤ m →
      c ≤ costScale μ p hr ∧ costScale μ p hr ≤ C * costScale μ p hm ∧
      c * costScale μ p hm ≤ width μ p hm ∧ (width μ p hm : ℝ) ≤ C * m ∧
      c * m ≤ freeAbsMean μ p hm ^ 2 * width μ p hm := by
  obtain ⟨d,hd,hmass⟩ := freeAbsMean_sq_mul_width_lower hμ
  obtain ⟨K,hK,hwidth⟩ := scales_linear hμ hp₀
  have hp₁ := label_pos hμ (hp₀.trans_le hI)
  have hw := weightSpread_pos hμ
  refine ⟨min (weightSpread μ) (min p₁⁻¹ d), max (shortCost+2) K,
    by positivity, hK.trans_le (le_max_right _ _), ?_⟩
  intro p hp m r hm hr hrm
  have hp' := hp₀.trans_le hp.1
  have hA := (costScale_pos hμ hp' hm).le
  have hm' : (0:ℝ) ≤ m := by exact_mod_cast hm.le
  refine ⟨(min_le_left _ _).trans (costScale_lower hμ hp' hr).2,
    (short_scale_le hμ hp' hm hr hrm).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hA),
    ?_, (hwidth p hp.1 hm).2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hm'),
    (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) hm').trans
      (hmass p hp' hm)⟩
  have hl := (min_le_right (weightSpread μ) _).trans (min_le_left p₁⁻¹ d)
  have hi := hl.trans (inv_anti₀ (label_pos hμ hp') hp.2)
  refine (mul_le_mul_of_nonneg_right hi hA).trans ?_
  rw [mul_comm, ← div_eq_mul_inv]
  exact (width_lower hμ hp' hm).le

end LPP.LowerTail
