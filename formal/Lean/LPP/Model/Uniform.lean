module

public import LPP.Model.Weights
public import Mathlib.Analysis.MeanInequalities

/-! # A concrete model satisfying (B)
The uniform law on the closed unit interval satisfies all three hypotheses.
This supplies a probability law for testing the general statements. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace LPP

def uniformWeights : Measure ℝ := volume.restrict (Icc 0 1)

instance : IsProbabilityMeasure uniformWeights := by
  constructor
  simp [uniformWeights, Real.volume_Icc]

theorem uniform_support : uniformWeights.support = Icc 0 1 := by
  apply Subset.antisymm
  · exact Measure.support_restrict_subset.trans
      (inter_subset_left.trans (isClosed_Icc.closure_eq.le))
  · have h : Ioo (0 : ℝ) 1 ⊆ uniformWeights.support := by
      simpa [interior_Icc, Measure.support_eq_univ, uniformWeights] using
        (Measure.interior_inter_support (μ := (volume : Measure ℝ)) (s := Icc 0 1))
    simpa [closure_Ioo zero_ne_one] using closure_minimal h Measure.isClosed_support

theorem uniform_cdf (x : ℝ) : cdf uniformWeights x = max (min x 1) 0 := by
  rw [cdf_eq_real, Measure.real, uniformWeights, Measure.restrict_apply measurableSet_Iic]
  have he : Iic x ∩ Icc (0 : ℝ) 1 = Icc 0 (min x 1) := by
    ext y
    simp only [mem_inter_iff, mem_Iic, mem_Icc, le_min_iff]
    tauto
  rw [he, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal']

theorem uniform_conditionB : ConditionB uniformWeights := by
  refine ⟨uniform_support, ?_, ?_⟩
  · intro a b t ht ht'
    have h := sub_pos.mpr ht'
    simp only [uniform_cdf]
    by_cases ha : a ≤ 0
    · rw [max_eq_right ((min_le_left _ _).trans ha), Real.zero_rpow h.ne', zero_mul]
      exact le_max_right _ _
    by_cases hb : b ≤ 0
    · rw [max_eq_right ((min_le_left _ _).trans hb), Real.zero_rpow ht.ne', mul_zero]
      exact le_max_right _ _
    have hma := le_min (le_of_not_ge ha) zero_le_one
    have hmb := le_min (le_of_not_ge hb) zero_le_one
    rw [max_eq_left hma, max_eq_left hmb]
    apply le_trans (Real.geom_mean_le_arith_mean2_weighted h.le ht.le hma hmb (by ring))
    apply le_trans _ (le_max_left _ _)
    refine le_min (add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) h.le)
      (mul_le_mul_of_nonneg_left (min_le_left _ _) ht.le)) ?_
    have h₁ := mul_le_mul_of_nonneg_left (min_le_right a 1) h.le
    have h₂ := mul_le_mul_of_nonneg_left (min_le_right b 1) ht.le
    linarith only [h₁, h₂]
  · refine ⟨(Icc (0 : ℝ) 1).indicator (fun _ => (1 : ℝ)), 1, zero_lt_one,
      measurable_const.indicator measurableSet_Icc, ?_, ?_, ?_⟩
    · intro x
      exact indicator_nonneg (fun _ _ => zero_le_one) _
    · have he : (fun x => ENNReal.ofReal ((Icc (0 : ℝ) 1).indicator
          (fun _ => (1 : ℝ)) x)) = (Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ≥0∞) := by
        funext x
        by_cases hx : x ∈ Icc (0 : ℝ) 1 <;> simp [hx]
      rw [he, withDensity_indicator_one measurableSet_Icc]
      rfl
    · exact memLp_indicator_const _ measurableSet_Icc.nullMeasurableSet _
        (Or.inr (by simp [Real.volume_Icc]))

end LPP
