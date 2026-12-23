module

public import LPP.LowerTail.Secant
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# The moment and probability bounds of Lemma 3.2

Proved. For (3.5) we integrate the secant bound directly from `-M/4`
when the CDF there is at most `1/4`. This avoids a second-moment estimate.
For (3.6) it suffices to bound the first absolute moment of a majorant.
-/

@[expose] public section

open MeasureTheory Filter

namespace LPP.LowerTail

noncomputable def absMean {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → ℝ) : ℝ :=
  ∫ ω, |X ω| ∂μ

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X U : Ω → ℝ} {M d h η : ℝ}

/-- Proved. Markov's inequality on a majorant gives a lower bound on the CDF. -/
theorem cdf_ge_of_majorant (hi : Integrable X μ) (hu : Integrable U μ)
    (hxu : X ≤ᵐ[μ] U) (hd : absMean μ U ≤ d) (hd' : 0 < d) (hη : 0 < η) :
    1 - η ≤ μ.real {ω | X ω ≤ d / η} := by
  let S := {ω | X ω ≤ d / η}
  have hs : NullMeasurableSet S μ := hi.aemeasurable.nullMeasurable measurableSet_Iic
  have hm : μ.real Sᶜ ≤ μ.real {ω | d / η ≤ |U ω|} := by
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae
    filter_upwards [hxu] with ω hω
    intro h'
    exact ((lt_of_not_ge h').le.trans hω).trans (le_abs_self _)
  rw [probReal_compl_eq_one_sub₀ hs] at hm
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (.of_forall fun _ => abs_nonneg _) hu.abs (d / η)
  have hbound : μ.real {ω | d / η ≤ |U ω|} ≤ η := by
    apply le_of_mul_le_mul_left _ (div_pos hd' hη)
    rw [div_mul_cancel₀ _ hη.ne']
    exact hmarkov.trans hd
  exact sub_le_comm.mp (hm.trans hbound)

private theorem cdf_four (hi : Integrable X μ) (hM : absMean μ X = M) (hM' : 0 < M) :
    μ.real {ω | X ω ≤ -(4 * M)} ≤ 1 / 4 ∧ 3 / 4 ≤ μ.real {ω | X ω ≤ 4 * M} := by
  constructor
  · have hmarkov := mul_meas_ge_le_integral_of_nonneg
      (.of_forall fun _ => abs_nonneg _) hi.abs (4 * M)
    refine le_trans (measureReal_mono (μ := μ) (s₂ := {ω | 4 * M ≤ |X ω|}) ?_) ?_
    · intro ω h
      change X ω ≤ -(4 * M) at h
      exact (show 4 * M ≤ -X ω by linarith).trans (neg_le_abs _)
    · apply le_of_mul_le_mul_left _ (show 0 < 4 * M by positivity)
      exact hmarkov.trans (hM.le.trans_eq (by ring))
  · convert cdf_ge_of_majorant hi hi (.of_forall fun _ => le_rfl) hM.le hM' (η := 1 / 4) (by norm_num)
      using 1 <;> ring_nf

/-- Proved. The exponential estimate of (3.5) holds even at the threshold. -/
theorem CDFLogConcave.left_tail (hc : CDFLogConcave μ X) (hi : Integrable X μ)
    (hM : absMean μ X = M) (hM' : 0 < M) (z : ℝ) :
    μ.real {ω | X ω ≤ -z * M} ≤ Real.exp (1 / 4) * Real.exp (-z / 16) := by
  rw [← Real.exp_add]
  rcases le_total z 4 with hz | hz
  · exact measureReal_le_one.trans (Real.one_le_exp (by linarith))
  obtain ⟨hl, hu⟩ := cdf_four hi hM hM'
  have htail := hc.secant (a := -(4 * M)) (b := 4 * M) (δ := 1 / 2)
    (by linarith) (by linarith) (mul_nonneg (sub_nonneg.mpr hz) hM'.le)
  rw [show -(4 * M) - (z - 4) * M = -z * M by ring,
      show -(1 / 2 / (4 * M - -(4 * M))) * ((z - 4) * M) =
        1 / 4 + -z / 16 by field_simp; ring] at htail
  exact htail.trans (mul_le_of_le_one_left (Real.exp_pos _).le measureReal_le_one)

/-- Proved. If the mean is nonpositive, a fixed fraction of the law lies to
the left of `-M/4`. The secant starts at this level. -/
theorem CDFLogConcave.mass_left (hc : CDFLogConcave μ X) (hi : Integrable X μ)
    (hM : absMean μ X = M) (hM' : 0 < M) (hmean : (∫ ω, X ω ∂μ) ≤ 0) :
    1 / 34 ≤ μ.real {ω | X ω ≤ -(M / 4)} := by
  by_contra! hsmall
  have htail := hc.overshoot hi (a := -(M / 4)) (b := 4 * M)
    (by linarith) (δ := 1 / 2) (by norm_num) (by linarith [(cdf_four hi hM hM').2])
  let Y (ω : Ω) := max (-(M / 4) - X ω) 0
  have hy : Integrable Y μ := ((integrable_const _).sub hi).sup (integrable_const _)
  have hbound : (∫ ω, |X ω| ∂μ) ≤ (∫ ω, X ω + M / 2 + 2 * Y ω ∂μ) := by
    apply integral_mono hi.abs ((hi.add (integrable_const _)).add (hy.const_mul _))
    intro ω
    change |X ω| ≤ X ω + M / 2 + 2 * Y ω
    have h₁ : 0 ≤ Y ω := le_max_right _ _
    have h₂ : -(M / 4) - X ω ≤ Y ω := le_max_left _ _
    rw [abs_le]
    constructor <;> linarith
  have hsum : Integrable (fun ω => X ω + M / 2) μ := hi.add (integrable_const _)
  rw [integral_add hsum (hy.const_mul 2),
    integral_add hi (integrable_const _), integral_const, probReal_univ, one_smul,
    integral_const_mul] at hbound
  change (∫ ω, Y ω ∂μ) ≤ _ at htail
  unfold absMean at hM
  linarith only [hmean, htail, hbound, hM, mul_lt_mul_of_pos_right hsmall hM']

/-- Proved. Equation (3.6) for a variable with a log-concave CDF and an
integrable majorant. The strict event in the hypothesis allows atoms. -/
theorem CDFLogConcave.neg_mean_le (hc : CDFLogConcave μ X) (hi : Integrable X μ)
    (hu : Integrable U μ) (hxu : X ≤ᵐ[μ] U) (hd : absMean μ U ≤ d) (hd' : 0 < d)
    (hh : 0 ≤ h) (hη : 0 < η) (hmass : η ≤ μ.real {ω | -h < X ω}) :
    -(∫ ω, X ω ∂μ) ≤ 4 * (h / η + d / η ^ 2) := by
  have hη' : η ≤ 1 := hmass.trans measureReal_le_one
  have hhi : μ.real {ω | X ω ≤ -h} ≤ 1 - η := by
    have he : {ω | -h < X ω} = {ω | X ω ≤ -h}ᶜ := by ext; simp
    have hs : NullMeasurableSet {ω | X ω ≤ -h} μ :=
      hi.aemeasurable.nullMeasurable measurableSet_Iic
    rw [he, probReal_compl_eq_one_sub₀ hs] at hmass
    linarith
  have hη₂ := half_pos hη
  have hlo := cdf_ge_of_majorant hi hu hxu hd hd' hη₂
  have hlt : -h < d / (η / 2) :=
    lt_of_le_of_lt (neg_nonpos.mpr hh) (div_pos hd' hη₂)
  have htail := hc.overshoot hi hlt hη₂ (by linarith)
  let Y (ω : Ω) := max (-h - X ω) 0
  have hy : Integrable Y μ := ((integrable_const _).sub hi).sup (integrable_const _)
  calc
    _ = ∫ ω, -X ω ∂μ := (integral_neg _).symm
    _ ≤ ∫ ω, h + Y ω ∂μ := by
      apply integral_mono hi.neg ((integrable_const _).add hy)
      intro ω
      change -X ω ≤ h + Y ω
      have : -h - X ω ≤ Y ω := le_max_left _ _
      linarith
    _ = h + ∫ ω, Y ω ∂μ := by
      rw [integral_add (integrable_const _) hy, integral_const, probReal_univ, one_smul]
    _ ≤ h + (d / (η / 2) - -h) / (η / 2) := by
      exact add_le_add le_rfl (htail.trans (mul_le_of_le_one_left
        (div_nonneg (sub_nonneg.mpr hlt.le) hη₂.le) measureReal_le_one))
    _ = h + 2 * (h / η) + 4 * (d / η ^ 2) := by field_simp; ring
    _ ≤ _ := by
      have : h ≤ h / η := (le_div_iff₀ hη).mpr (mul_le_of_le_one_right hh hη')
      linarith

end LPP.LowerTail
