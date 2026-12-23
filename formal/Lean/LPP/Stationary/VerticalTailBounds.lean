module

public import LPP.Stationary.VerticalTailPath
public import LPP.Stationary.ExponentialSegment
import Mathlib.Tactic.Linarith

/-!
# Two probability bounds for the vertical increment, p. 35

Proved for the row sum and conditional on the profile comparison for
the horizontal input. The two events use the same displacement `k`.
They need no independence. We bound the final weight separately by one,
so the row concentration bound uses exactly `k` departure weights.
-/

@[expose] public section
noncomputable section

open MeasureTheory
open scoped ENNReal

namespace LPP.Stationary.VerticalTail

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p r a c z : ℝ}

/-- Proved. For a positive gap `δ` the two bounds admit a common decay rate. -/
theorem rates {P δ : ℝ} (hP : 0 < P) (hδ : 0 < δ) :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1/2 ∧ ∃ c : ℝ, 0 < c ∧
      c ≤ a/P * δ - 2*a^2 ∧ c ≤ a/P/2 ∧ c ≤ 2*δ^2 ∧ c ≤ 2*δ := by
  let a := min (1/2) (δ/P/4)
  have ha : 0 < a := lt_min (by norm_num) (by positivity)
  have ha' : a ≤ δ/P/4 := min_le_right _ _
  have hb : 0 < a/P * δ - 2*a^2 := by
    rw [div_mul_eq_mul_div, mul_div_assoc]
    nlinarith [mul_le_mul_of_nonneg_left ha' ha.le]
  refine ⟨a,ha,min_le_left _ _,min (min (a/P * δ - 2*a^2) (a/P/2))
    (min (2*δ^2) (2*δ)),?_,?_,?_,?_,?_⟩
  · exact lt_min (lt_min hb (by positivity)) (by positivity)
  · exact (min_le_left _ _).trans (min_le_left _ _)
  · exact (min_le_left _ _).trans (min_le_right _ _)
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact (min_le_right _ _).trans (min_le_right _ _)

private theorem row_mean (hμ : ConditionB μ) (n k : ℕ) :
    Shape.meanPassage μ (row_le n k) ≤ (∫ t, t ∂μ) * k := by
  have h : (0 : Site) ≤ ((k : ℤ),0) := ⟨Int.natCast_nonneg _,le_rfl⟩
  have ha : Shape.meanPassage μ h ≤ Shape.g μ h := by
    simpa [Shape.expected] using Shape.expected_div_le_shape hμ h (n := 1) one_ne_zero
  rw [← Shape.meanPassage_translate μ (timeSite (n+1)), Shape.shape_axis hμ h (Or.inr rfl)]
    at ha
  simpa [layer, rowEnd, timeSite, Prod.mk_add_mk, mul_comm] using ha

theorem row_tail (hμ : ConditionB μ) (n k : ℕ) (hz : 0 ≤ z)
    (hr : (∫ t, t ∂μ) < r) (hc : c ≤ 2 * (r - (∫ t, t ∂μ)) ^ 2)
    (hc' : c ≤ 2 * (r - (∫ t, t ∂μ))) :
    (iid μ).real {ω | r*k + z/2 < rowPassage n k ω} ≤
      2 * Real.exp (-c * k - c * z) := by
  rcases k.eq_zero_or_pos with rfl | hk
  · have he (ω : Environment) : rowPassage n 0 ω = 0 := passage_self ω (timeSite (n+1))
    have hs : {ω | r*(0 : ℕ) + z/2 < rowPassage n 0 ω} = ∅ := by
      ext ω
      simp [he]
      linarith
    rw [hs, measureReal_empty]
    positivity
  let d := r - (∫ t, t ∂μ)
  have hd : 0 < d := sub_pos.mpr hr
  have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hl : layer (timeSite (n+1)) < layer (rowEnd n k) := by
    simp [timeSite,layer,rowEnd,hk]
  have ht := Shape.passage_tail hμ (row_le n k) hl
    (show 0 ≤ d * k + z/2 by positivity)
  have he : ((layer (rowEnd n k) - layer (timeSite (n+1)) : ℤ) : ℝ) = k := by
    simp [layer,rowEnd,timeSite]
  rw [he, ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)] at ht
  have hsub : {ω | r*k + z/2 < rowPassage n k ω} ⊆
      {ω | d*k + z/2 < |rowPassage n k ω - Shape.meanPassage μ (row_le n k)|} := by
    intro ω hω
    change r*k + z/2 < rowPassage n k ω at hω
    change d*k + z/2 < |rowPassage n k ω - Shape.meanPassage μ (row_le n k)|
    apply lt_of_lt_of_le _ (le_abs_self _)
    unfold d
    linarith only [hω,row_mean hμ n k]
  refine (measureReal_mono hsub).trans (ht.trans ?_)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [Real.exp_le_exp, div_le_iff₀ hk']
  change c ≤ 2*d^2 at hc
  change c ≤ 2*d at hc'
  linarith only [mul_le_mul_of_nonneg_right hc (sq_nonneg (k : ℝ)),
    mul_le_mul_of_nonneg_right hc' (mul_nonneg hz hk'.le), sq_nonneg z]

theorem input_tail (hμ : ConditionB μ) (hp : (∫ t, t ∂μ) < p)
    {n : ℕ} (hn : ProfileComparison μ p n) (k : ℕ) (hz : 0 ≤ z)
    (ha : 0 ≤ a) (ha' : a ≤ 1/2) (hc : c ≤ a/(p+1) * (p-r) - 2*a^2)
    (hc' : c ≤ a/(p+1)/2) :
    (iid μ).real {ω | horizontalInput k (sample p (Shape.price μ p) n ω) ≤
        (p+1)*k - ((p-r)*k + z/2)} ≤ Real.exp (-c * k - c * z) := by
  have ht := (profile_increment_test hμ hp hn).left_tail k ((p-r)*k + z/2) ha ha'
  rw [profileLaw_val, map_measureReal_apply (measurable_sample _ _ _)
    (measurableSet_le (continuous_horizontalInput _).measurable measurable_const)] at ht
  refine ht.trans (Real.exp_le_exp.mpr ?_)
  linarith only [mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg k),
    mul_le_mul_of_nonneg_right hc' hz]

end LPP.Stationary.VerticalTail
