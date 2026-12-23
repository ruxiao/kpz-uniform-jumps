module

public import LPP.Model.Quantile
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith

/-!
# The density in the marked-vertex calculation, p. 40

Any version of the density from (B) suffices. Log concavity of the CDF
forces each derivative in the open interval to be strictly positive,
by comparison with a secant of the log CDF. This gives the positivity
needed almost everywhere for Lebesgue integration.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal

namespace LPP.ConditionB

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] (h : ConditionB μ)

def steinDensity : ℝ → ℝ := h.density.choose

private theorem steinDensity_spec : Measurable h.steinDensity ∧
    (∀ x, 0 ≤ h.steinDensity x) ∧
    μ = volume.withDensity (fun x ↦ ENNReal.ofReal (h.steinDensity x)) := by
  obtain ⟨_, _, hm, hn, he, _⟩ := h.density.choose_spec
  exact ⟨hm, hn, he⟩

theorem measurable_steinDensity : Measurable h.steinDensity := h.steinDensity_spec.1

theorem steinDensity_nonneg (x : ℝ) : 0 ≤ h.steinDensity x := h.steinDensity_spec.2.1 x

theorem withDensity_steinDensity :
    μ = volume.withDensity (fun x ↦ ENNReal.ofReal (h.steinDensity x)) :=
  h.steinDensity_spec.2.2

theorem integral_steinDensity (g : ℝ → ℝ) :
    (∫ x, g x ∂μ) = ∫ x, h.steinDensity x * g x := by
  have ht := integral_withDensity_eq_integral_toReal_smul
    (μ := volume) h.measurable_steinDensity.ennreal_ofReal (by simp) g
  rw [← h.withDensity_steinDensity] at ht
  simpa only [ENNReal.toReal_ofReal (h.steinDensity_nonneg _), smul_eq_mul] using ht

theorem integrable_steinDensity_iff (g : ℝ → ℝ) :
    Integrable g μ ↔ Integrable (fun x ↦ h.steinDensity x * g x) volume := by
  have ht := integrable_withDensity_iff_integrable_smul'
    (μ := volume) (g := g) h.measurable_steinDensity.ennreal_ofReal (by simp)
  rw [← h.withDensity_steinDensity] at ht
  simpa only [ENNReal.toReal_ofReal (h.steinDensity_nonneg _), smul_eq_mul] using ht

theorem integrable_steinDensity : Integrable h.steinDensity volume := by
  simpa using (h.integrable_steinDensity_iff _).mp (integrable_const (1 : ℝ))

theorem cdf_eq_integral_steinDensity (x : ℝ) :
    cdf μ x = ∫ t in Iic x, h.steinDensity t := by
  have he := h.integral_steinDensity ((Iic x).indicator fun _ ↦ 1)
  rw [integral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul, mul_one] at he
  rw [cdf_eq_real, he, ← integral_indicator measurableSet_Iic]
  apply integral_congr_ae
  exact Eventually.of_forall fun t ↦ by by_cases ht : t ∈ Iic x <;> simp [ht]

theorem cdf_eq_intervalIntegral_steinDensity :
    (cdf μ : ℝ → ℝ) = fun x ↦ ∫ t in (0 : ℝ)..x, h.steinDensity t := by
  funext x
  rw [← intervalIntegral.integral_Iic_sub_Iic h.integrable_steinDensity.integrableOn
    h.integrable_steinDensity.integrableOn, ← h.cdf_eq_integral_steinDensity,
    ← h.cdf_eq_integral_steinDensity, h.cdf_zero, sub_zero]

theorem ae_hasDerivAt_cdf : ∀ᵐ x : ℝ, HasDerivAt (cdf μ) (h.steinDensity x) x := by
  rw [h.cdf_eq_intervalIntegral_steinDensity]
  exact (LocallyIntegrable.ae_hasDerivAt_integral
    h.integrable_steinDensity.locallyIntegrable).mono fun _ ht ↦ ht 0

include h

theorem absolutelyContinuous_cdf : AbsolutelyContinuousOnInterval (cdf μ) 0 1 := by
  rw [h.cdf_eq_intervalIntegral_steinDensity]
  exact (h.integrable_steinDensity.intervalIntegrable).absolutelyContinuousOnInterval_intervalIntegral
    (by simp)

theorem cdf_mem_Ioo {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : cdf μ x ∈ Ioo (0 : ℝ) 1 := by
  have ht : x ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hx
  exact ⟨h.cdf_zero.symm.trans_lt (h.strictMonoOn_cdf (left_mem_Icc.mpr zero_le_one) ht hx.1),
    (h.strictMonoOn_cdf ht (right_mem_Icc.mpr zero_le_one) hx.2).trans_eq h.cdf_one⟩

theorem concaveOn_log_cdf :
    ConcaveOn ℝ (Ioo (0 : ℝ) 1) (fun x ↦ Real.log (cdf μ x)) := by
  refine ⟨convex_Ioo _ _, fun x hx y hy a b ha hb hab ↦ ?_⟩
  rcases ha.eq_or_lt with rfl | ha
  · simp_all
  rcases hb.eq_or_lt with rfl | hb
  · simp_all
  have hx' := (h.cdf_mem_Ioo hx).1
  have hy' := (h.cdf_mem_Ioo hy).1
  have hp := mul_pos (Real.rpow_pos_of_pos hx' (1 - b)) (Real.rpow_pos_of_pos hy' b)
  have he := Real.log_le_log hp (h.logConcave x y b hb (by linarith))
  rw [Real.log_mul (Real.rpow_pos_of_pos hx' _).ne' (Real.rpow_pos_of_pos hy' _).ne',
    Real.log_rpow hx', Real.log_rpow hy', show 1 - b = a by linarith] at he
  exact he

theorem cdf_deriv_pos {x d : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hd : HasDerivAt (cdf μ) d x) : 0 < d := by
  obtain ⟨y, hxy, hy⟩ := exists_between hx.2
  have hy' : y ∈ Ioo (0 : ℝ) 1 := ⟨hx.1.trans hxy, hy⟩
  have hp := (h.cdf_mem_Ioo hx).1
  have hl := hd.log hp.ne'
  have he := h.concaveOn_log_cdf.slope_le_deriv hx hy' hxy hl.differentiableAt
  rw [slope_def_field, hl.deriv] at he
  have hlt := Real.log_lt_log hp
    (h.strictMonoOn_cdf (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hy') hxy)
  have hpos := (div_pos (sub_pos.mpr hlt) (sub_pos.mpr hxy)).trans_le he
  simpa using (lt_div_iff₀ hp).mp hpos

theorem ae_steinDensity_pos :
    ∀ᵐ x : ℝ, x ∈ Ioo (0 : ℝ) 1 → 0 < h.steinDensity x :=
  h.ae_hasDerivAt_cdf.mono fun _ hd hx ↦ h.cdf_deriv_pos hx hd

theorem absolutelyContinuous_volume : μ ≪ volume := by
  rw [h.withDensity_steinDensity]
  exact withDensity_absolutelyContinuous _ _

theorem ae_open_unit : ∀ᵐ x ∂μ, x ∈ Ioo (0 : ℝ) 1 := by
  have := h.nullSingleton
  filter_upwards [h.ae_unit, μ.ae_ne 0, μ.ae_ne 1] with x hx h0 h1
  exact ⟨lt_of_le_of_ne hx.1 h0.symm, lt_of_le_of_ne hx.2 h1⟩

end LPP.ConditionB

