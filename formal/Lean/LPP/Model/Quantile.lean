module

public import LPP.Model.Weights
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# The exponential coordinate in Lemma 3.2 (pp. 1, 37)
For a weight law satisfying (B), the inverse CDF at exp(u) is increasing and
convex on the negative half-line. We allow zero as an endpoint.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal

namespace LPP.ConditionB

/-- Logarithm of a uniform random variable. -/
def negExp : Measure ℝ :=
  (volume.restrict (Iio (0 : ℝ))).withDensity (fun u => ENNReal.ofReal (Real.exp u))

private theorem mass (a : ℝ) :
    (∫⁻ u in Iic a, ENNReal.ofReal (Real.exp u)) = ENNReal.ofReal (Real.exp a) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_Iic a)
    (Eventually.of_forall fun u => (Real.exp_pos u).le), integral_exp_Iic]

instance : IsProbabilityMeasure negExp := by
  constructor
  rw [negExp, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    restrict_Iio_eq_restrict_Iic, mass, Real.exp_zero, ENNReal.ofReal_one]

theorem negExp_Iic {a : ℝ} (ha : a ≤ 0) : negExp (Iic a) = ENNReal.ofReal (Real.exp a) := by
  rw [negExp, withDensity_apply _ measurableSet_Iic, restrict_Iio_eq_restrict_Iic,
    Measure.restrict_restrict measurableSet_Iic, inter_eq_left.mpr (Iic_subset_Iic.mpr ha), mass]

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] (h : ConditionB μ)

include h

theorem nullSingleton : NullSingletonClass μ := by
  obtain ⟨f, _, _, _, _, he, _⟩ := h.density
  constructor
  intro x
  rw [he]
  exact withDensity_absolutelyContinuous _ _ (measure_singleton x)

theorem continuous_cdf : Continuous (cdf μ) := by
  have := h.nullSingleton
  apply continuous_iff_continuousAt.mpr
  intro x
  rw [(cdf μ).mono.continuousAt_iff_leftLim_eq_rightLim, (cdf μ).rightLim_eq]
  have hjump := (cdf μ).measure_singleton x
  rw [measure_cdf, measure_singleton, eq_comm, ENNReal.ofReal_eq_zero,
    sub_nonpos] at hjump
  exact le_antisymm ((cdf μ).mono.leftLim_le le_rfl) hjump

theorem strictMonoOn_cdf : StrictMonoOn (cdf μ) (Icc (0 : ℝ) 1) := by
  intro a ha b hb hab
  obtain ⟨x, hax, hxb⟩ := exists_between hab
  have hx : x ∈ μ.support := by
    rw [h.support]
    exact ⟨ha.1.trans hax.le, hxb.le.trans hb.2⟩
  have hm : 0 < μ (Ioc a b) := (Measure.mem_support_iff_forall x).mp hx _ (Ioc_mem_nhds hax hxb)
  have he := (cdf μ).measure_Ioc a b
  rw [measure_cdf] at he
  rw [he, ENNReal.ofReal_pos, sub_pos] at hm
  exact hm

theorem ae_unit : ∀ᵐ x ∂μ, x ∈ Icc (0 : ℝ) 1 := by
  rw [← h.support]
  exact Measure.support_mem_ae

theorem cdf_zero : cdf μ 0 = 0 := by
  have := h.nullSingleton
  have he : Iic (0 : ℝ) =ᵐ[μ] ({0} : Set ℝ) := by
    filter_upwards [h.ae_unit] with x hx
    exact ⟨fun h0 => le_antisymm h0 hx.1, fun h0 => (show x = 0 from h0).le⟩
  rw [cdf_eq_real, Measure.real, measure_congr he, measure_singleton, ENNReal.toReal_zero]

theorem cdf_one : cdf μ 1 = 1 := by
  have he : Iic (1 : ℝ) =ᵐ[μ] (univ : Set ℝ) := by
    filter_upwards [h.ae_unit] with x hx
    exact ⟨fun _ => trivial, fun _ => hx.2⟩
  rw [cdf_eq_real, Measure.real, measure_congr he, measure_univ, ENNReal.toReal_one]

theorem exists_quantile (u : ℝ) (hu : u ≤ 0) :
    ∃ x ∈ Icc (0 : ℝ) 1, cdf μ x = Real.exp u := by
  apply intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) h.continuous_cdf.continuousOn
  rw [h.cdf_zero, h.cdf_one]
  exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr hu⟩

def logQuantile (u : ℝ) : ℝ :=
  (h.exists_quantile (min u 0) (min_le_right ..)).choose

theorem logQuantile_mem (u : ℝ) : h.logQuantile u ∈ Icc (0 : ℝ) 1 :=
  (h.exists_quantile (min u 0) (min_le_right ..)).choose_spec.1

theorem cdf_logQuantile (u : ℝ) : cdf μ (h.logQuantile u) = Real.exp (min u 0) :=
  (h.exists_quantile (min u 0) (min_le_right ..)).choose_spec.2

theorem monotone_logQuantile : Monotone h.logQuantile := by
  intro u v huv
  rw [← h.strictMonoOn_cdf.le_iff_le (h.logQuantile_mem u) (h.logQuantile_mem v),
    h.cdf_logQuantile, h.cdf_logQuantile]
  exact Real.exp_le_exp.mpr (min_le_min huv le_rfl)

theorem measurable_logQuantile : Measurable h.logQuantile := h.monotone_logQuantile.measurable

theorem convexOn_logQuantile : ConvexOn ℝ (Iio 0) h.logQuantile := by
  refine ⟨convex_Iio _, fun u hu v hv a b ha hb hab => ?_⟩
  rcases ha.eq_or_lt with rfl | ha
  · simp_all
  rcases hb.eq_or_lt with rfl | hb
  · simp_all
  have hx := (convex_Icc (0 : ℝ) 1) (h.logQuantile_mem u) (h.logQuantile_mem v) ha.le hb.le hab
  have hn : a * u + b * v ≤ 0 := (add_neg (mul_neg_of_pos_of_neg ha hu)
    (mul_neg_of_pos_of_neg hb hv)).le
  rw [← h.strictMonoOn_cdf.le_iff_le (h.logQuantile_mem _) hx]
  simp only [smul_eq_mul, h.cdf_logQuantile, min_eq_left hn, Real.exp_add]
  rw [mul_comm a u, mul_comm b v, Real.exp_mul, Real.exp_mul]
  have hc := h.logConcave (h.logQuantile u) (h.logQuantile v) b hb (by linarith)
  rwa [h.cdf_logQuantile, h.cdf_logQuantile, min_eq_left (le_of_lt hu),
    min_eq_left (le_of_lt hv), show 1 - b = a by linarith] at hc

theorem map_logQuantile : negExp.map h.logQuantile = μ := by
  refine Measure.ext_of_Iic _ _ fun x => ?_
  rw [Measure.map_apply h.measurable_logQuantile measurableSet_Iic, ← ofReal_cdf]
  rcases le_or_gt x 0 with hx | hx
  · have hz : cdf μ x = 0 := le_antisymm ((monotone_cdf μ hx).trans_eq h.cdf_zero)
      (cdf_nonneg μ _)
    have he : h.logQuantile ⁻¹' Iic x = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro u hu
      have hb := monotone_cdf μ (show h.logQuantile u ≤ x from hu)
      rw [h.cdf_logQuantile, hz] at hb
      exact (Real.exp_pos _).not_ge hb
    rw [he, measure_empty, hz, ENNReal.ofReal_zero]
  rcases le_or_gt 1 x with hx' | hx'
  · have ho : cdf μ x = 1 := le_antisymm (cdf_le_one μ _)
      (h.cdf_one.symm.le.trans (monotone_cdf μ hx'))
    have he : h.logQuantile ⁻¹' Iic x = univ :=
      eq_univ_of_forall fun u => (h.logQuantile_mem u).2.trans hx'
    rw [he, measure_univ, ho, ENNReal.ofReal_one]
  have hi : x ∈ Icc (0 : ℝ) 1 := ⟨hx.le, hx'.le⟩
  have hpos := h.strictMonoOn_cdf (left_mem_Icc.mpr zero_le_one) hi hx
  have hlt := h.strictMonoOn_cdf hi (right_mem_Icc.mpr zero_le_one) hx'
  rw [h.cdf_zero] at hpos
  rw [h.cdf_one] at hlt
  have hn := Real.log_neg hpos hlt
  have he : h.logQuantile ⁻¹' Iic x = Iic (Real.log (cdf μ x)) := by
    ext u
    rw [mem_preimage, mem_Iic, mem_Iic, ← h.strictMonoOn_cdf.le_iff_le (h.logQuantile_mem u) hi,
      h.cdf_logQuantile, ← Real.le_log_iff_exp_le hpos, min_le_iff, or_iff_left hn.not_ge]
  rw [he, negExp_Iic hn.le, Real.exp_log hpos]

end LPP.ConditionB
