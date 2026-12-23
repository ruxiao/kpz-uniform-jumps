module

public import LPP.LowerTail.SteinDensity
import Mathlib.Tactic.Linarith

/-!
# Scalar integration by parts for a marked weight, p. 40

The test may be any function absolutely continuous on the weight interval.
The proof first changes measure, and then integrates by parts on [0,1].
The boundary terms vanish because F(1−F) vanishes at both endpoints.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal

namespace LPP.ConditionB

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] (h : ConditionB μ)

def steinFactor (μ : Measure ℝ) [IsProbabilityMeasure μ] (x : ℝ) : ℝ :=
  cdf μ x * (1 - cdf μ x)

/-- The value at a zero of the selected density is immaterial. -/
def steinTau (x : ℝ) : ℝ := steinFactor μ x / h.steinDensity x

theorem measurable_steinTau : Measurable h.steinTau :=
  (h.continuous_cdf.measurable.mul
    (measurable_const.sub h.continuous_cdf.measurable)).div h.measurable_steinDensity

theorem steinTau_nonneg (x : ℝ) : 0 ≤ h.steinTau x :=
  div_nonneg (mul_nonneg (cdf_nonneg μ x) (sub_nonneg.mpr (cdf_le_one μ x)))
    (h.steinDensity_nonneg x)

theorem ae_steinTau_pos : ∀ᵐ x ∂μ, 0 < h.steinTau x := by
  filter_upwards [h.ae_open_unit,
    h.ae_steinDensity_pos.filter_mono h.absolutelyContinuous_volume.ae_le] with x hx hd
  have ht := h.cdf_mem_Ioo hx
  exact div_pos (mul_pos ht.1 (sub_pos.mpr ht.2)) (hd hx)

theorem ae_steinDensity_mul_steinTau :
    ∀ᵐ x : ℝ, h.steinDensity x * h.steinTau x = steinFactor μ x := by
  filter_upwards [h.ae_steinDensity_pos] with x hd
  by_cases hx : x ∈ Ioo (0 : ℝ) 1
  · exact mul_div_cancel₀ _ (hd hx).ne'
  have hz : steinFactor μ x = 0 := by
    rcases le_or_gt x 0 with h0 | h0
    · have he := le_antisymm ((monotone_cdf μ h0).trans_eq h.cdf_zero) (cdf_nonneg μ x)
      simp [steinFactor, he]
    have h1 : 1 ≤ x := le_of_not_gt (fun hx' ↦ hx ⟨h0, hx'⟩)
    have he := le_antisymm (cdf_le_one μ x) (h.cdf_one.symm.trans_le (monotone_cdf μ h1))
    simp [steinFactor, he]
  simp [steinTau, hz]

theorem integrable_steinTau : Integrable h.steinTau μ := by
  have hi : IntegrableOn (steinFactor μ) (Icc (0 : ℝ) 1) volume :=
    (h.continuous_cdf.mul (continuous_const.sub h.continuous_cdf)).continuousOn.integrableOn_Icc
  have he : μ.restrict (Icc (0 : ℝ) 1) = μ := Measure.restrict_eq_self_of_ae_mem h.ae_unit
  have hj : Integrable ((Icc (0 : ℝ) 1).indicator h.steinTau) μ := by
    rw [h.integrable_steinDensity_iff]
    refine (hi.integrable_indicator measurableSet_Icc).congr ?_
    filter_upwards [h.ae_steinDensity_mul_steinTau] with x hx
    by_cases hm : x ∈ Icc (0 : ℝ) 1 <;> simp [hm, hx]
  rw [integrable_indicator_iff measurableSet_Icc, IntegrableOn, he] at hj
  exact hj

theorem ae_hasDerivAt_steinFactor :
    ∀ᵐ x : ℝ, HasDerivAt (steinFactor μ) (-((2 * cdf μ x - 1) * h.steinDensity x)) x := by
  filter_upwards [h.ae_hasDerivAt_cdf] with x hx
  have he := hx.mul (hx.const_sub 1)
  unfold steinFactor
  convert he using 1
  ring

theorem integral_unit_steinDensity (g : ℝ → ℝ) :
    (∫ x, g x ∂μ) = ∫ x in (0 : ℝ)..1, h.steinDensity x * g x := by
  have hm : ∀ᵐ x ∂μ, x ∈ Ioc (0 : ℝ) 1 :=
    h.ae_open_unit.mono fun _ hx ↦ ⟨hx.1, hx.2.le⟩
  have he := h.integral_steinDensity ((Ioc (0 : ℝ) 1).indicator g)
  rw [integral_indicator measurableSet_Ioc, Measure.restrict_eq_self_of_ae_mem hm] at he
  rw [he, intervalIntegral.integral_of_le zero_le_one, ← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  exact Eventually.of_forall fun x ↦ by by_cases hx : x ∈ Ioc (0 : ℝ) 1 <;> simp [hx]

include h in
theorem absolutelyContinuous_steinFactor :
    AbsolutelyContinuousOnInterval (steinFactor μ) 0 1 := by
  have hc : AbsolutelyContinuousOnInterval (fun _ ↦ (1 : ℝ)) 0 1 :=
    (LipschitzWith.const 1).lipschitzOnWith.absolutelyContinuousOnInterval
  exact h.absolutelyContinuous_cdf.fun_mul (hc.sub h.absolutelyContinuous_cdf)

/-- The scalar identity before conditioning on the other site weights. -/
theorem integral_stein {g : ℝ → ℝ} (hg : AbsolutelyContinuousOnInterval g 0 1) :
    (∫ x, g x * (2 * cdf μ x - 1) ∂μ) = ∫ x, h.steinTau x * deriv g x ∂μ := by
  rw [h.integral_unit_steinDensity, h.integral_unit_steinDensity]
  have he := hg.integral_mul_deriv_eq_deriv_mul h.absolutelyContinuous_steinFactor
  have h0 : steinFactor μ 0 = 0 := by simp [steinFactor, h.cdf_zero]
  have h1 : steinFactor μ 1 = 0 := by simp [steinFactor, h.cdf_one]
  rw [h1, h0, mul_zero, mul_zero, sub_zero, zero_sub] at he
  calc
    _ = -(∫ x in (0 : ℝ)..1, g x * deriv (steinFactor μ) x) := by
      rw [← intervalIntegral.integral_neg]
      apply intervalIntegral.integral_congr_ae
      filter_upwards [h.ae_hasDerivAt_steinFactor] with x hx _
      rw [hx.deriv]
      ring
    _ = ∫ x in (0 : ℝ)..1, deriv g x * steinFactor μ x := by rw [he, neg_neg]
    _ = _ := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [h.ae_steinDensity_mul_steinTau] with x hx _
      rw [← mul_assoc, hx, mul_comm]

include h in
theorem integral_cdf_centered : (∫ x, 2 * cdf μ x - 1 ∂μ) = 0 := by
  have hc : AbsolutelyContinuousOnInterval (fun _ ↦ (1 : ℝ)) 0 1 :=
    (LipschitzWith.const 1).lipschitzOnWith.absolutelyContinuousOnInterval
  simpa using h.integral_stein hc

theorem exists_steinTau_laplace :
    ∃ L : ℝ, 0 < L ∧ (∫ x, Real.exp (-L * h.steinTau x) ∂μ) < 1 / 4 := by
  let g := fun n : ℕ ↦ fun x ↦ Real.exp (-(n : ℝ) * h.steinTau x)
  have hg (n : ℕ) : Measurable (g n) :=
    (measurable_const.mul h.measurable_steinTau).exp
  have hb (n : ℕ) : ∀ᵐ x ∂μ, ‖g n x‖ ≤ (1 : ℝ) := by
    refine Eventually.of_forall fun x ↦ ?_
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg n))
      (h.steinTau_nonneg x)
  have hl : ∀ᵐ x ∂μ, Tendsto (fun n ↦ g n x) atTop (𝓝 0) := by
    filter_upwards [h.ae_steinTau_pos] with x hx
    simpa only [g, neg_mul, Function.comp_def] using
      Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_mul_const hx)
  have he := tendsto_integral_of_dominated_convergence (μ := μ) (F := g) (f := fun _ ↦ 0)
    (fun _ ↦ 1) (fun n ↦ (hg n).aestronglyMeasurable) (integrable_const _) hb hl
  rw [integral_zero] at he
  obtain ⟨n, hn, hn'⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    (he.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))).exists
  exact ⟨n, by exact_mod_cast hn, hn'⟩

end LPP.ConditionB

