module

public import LPP.LowerTail.ConditionB
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Lemma 3.2 for independent exponential weights

For rate `r > 0`, the quantile at `exp u` is `-log (1 - exp u) / r` on the
negative half-line. Its convexity follows from convexity of the exponential
and concavity and monotonicity of the logarithm.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace LPP.LowerTail

/-- The transformed exponential quantile. Only its values for `u < 0` enter the law. -/
noncomputable def expLogQuantile (r u : ℝ) : ℝ := -Real.log (1 - Real.exp u) / r

theorem measurable_expLogQuantile (r : ℝ) : Measurable (expLogQuantile r) := by
  unfold expLogQuantile
  fun_prop

variable {r : ℝ}

/-- Proved. The transformed exponential quantile is convex on the negative half-line. -/
theorem convexOn_expLogQuantile (hr : 0 < r) :
    ConvexOn ℝ (Iio 0) (expLogQuantile r) := by
  refine ⟨convex_Iio _, fun x hx y hy a b ha hb hab => ?_⟩
  have hx' : 0 < 1 - Real.exp x := sub_pos.mpr (Real.exp_lt_one_iff.mpr hx)
  have hy' : 0 < 1 - Real.exp y := sub_pos.mpr (Real.exp_lt_one_iff.mpr hy)
  have hp : 0 < a * (1 - Real.exp x) + b * (1 - Real.exp y) :=
    (convex_Ioi (0 : ℝ)) hx' hy' ha hb hab
  have hlog := strictConcaveOn_log_Ioi.concaveOn.2 hx' hy' ha hb hab
  have he := convexOn_exp.2 (mem_univ x) (mem_univ y) ha hb hab
  simp only [smul_eq_mul] at hlog he ⊢
  have hm := hlog.trans (Real.log_le_log hp
    (show a * (1 - Real.exp x) + b * (1 - Real.exp y) ≤ 1 - Real.exp (a * x + b * y) by
      linarith only [he, hab]))
  unfold expLogQuantile
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right (by linarith only [hm]) hr.le

private theorem negExp_exp_le {a : ℝ} (ha : a ≤ 1) :
    ConditionB.negExp {u | Real.exp u ≤ a} = ENNReal.ofReal a := by
  rcases le_or_gt a 0 with h | h
  · have hempty : {u | Real.exp u ≤ a} = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun u hu => (Real.exp_pos u).not_ge (le_trans hu h)
    rw [hempty, measure_empty, ENNReal.ofReal_eq_zero.mpr h]
  · have he : {u | Real.exp u ≤ a} = Iic (Real.log a) := by
      ext u
      exact (Real.le_log_iff_exp_le h).symm
    rw [he, ConditionB.negExp_Iic (Real.log_nonpos h.le ha), Real.exp_log h]

/-- Proved. The auxiliary law pushes forward to the exponential distribution of rate `r`. -/
theorem map_expLogQuantile (hr : 0 < r) :
    ConditionB.negExp.map (expLogQuantile r) = expMeasure r := by
  have := isProbabilityMeasure_expMeasure hr
  have hneg : ∀ᵐ u ∂ConditionB.negExp, u < 0 := by
    apply (withDensity_absolutelyContinuous _ _).ae_le
    exact ae_restrict_mem measurableSet_Iio
  refine Measure.ext_of_Iic _ _ fun t => ?_
  rw [Measure.map_apply (measurable_expLogQuantile r) measurableSet_Iic, ← ofReal_cdf,
    cdf_expMeasure_eq hr]
  have he : expLogQuantile r ⁻¹' Iic t =ᵐ[ConditionB.negExp]
      {u | Real.exp u ≤ 1 - Real.exp (-(r * t))} := by
    filter_upwards [hneg] with u hu
    have hu' := sub_pos.mpr (Real.exp_lt_one_iff.mpr hu)
    rw [mem_preimage, mem_Iic, expLogQuantile, div_le_iff₀ hr,
      neg_le, Real.le_log_iff_exp_le hu', mul_comm t r]
    exact le_sub_comm
  rw [measure_congr he, negExp_exp_le (sub_le_self _ (Real.exp_pos _).le)]
  split_ifs with ht
  · rfl
  rw [ENNReal.ofReal_zero, ENNReal.ofReal_eq_zero, sub_nonpos, Real.one_le_exp_iff]
  exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hr.le (not_le.mp ht).le)

/-- Proved. The exponential case of the CDF assertion of Lemma 3.2 on pp. 37–38.
The rates may vary by coordinate. -/
theorem affineMax_cdf_logConcave_of_exponential {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {W : Fin n → Ω → ℝ}
    [Fintype ι] [Nonempty ι] (hW : ∀ i, AEMeasurable (W i) P) (hind : iIndepFun W P)
    {rate : Fin n → ℝ} (hr : ∀ i, 0 < rate i) (hlaw : ∀ i, P.map (W i) = expMeasure (rate i))
    {a : ι → Fin n → ℝ} (ha : ∀ j i, 0 ≤ a j i) (b : ι → ℝ) :
    CDFLogConcave P (fun ω => affineMax a b (fun i => W i ω)) := by
  have hm (i : Fin n) := measurable_expLogQuantile (rate i)
  have hφ := hasQuantileLaw_of_independent hW hind hm
    (fun i => (map_expLogQuantile (hr i)).trans (hlaw i).symm)
  exact affineMax_cdf_logConcave hφ hm (fun i => convexOn_expLogQuantile (hr i)) ha b

end LPP.LowerTail
