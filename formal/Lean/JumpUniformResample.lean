import JumpScoreResample
import LPP.Model.Uniform

noncomputable section
open MeasureTheory Set
namespace KpzJumpAudit.FiniteLPP

/-- Elementary cube lower bound for the upward-increment second
moment; a direct lower bound suffices for the variance argument. -/
theorem uniform_increase_cube (w : ℝ) (hw : w∈Icc (0:ℝ) 1) :
    (1-w)^3/8≤∫ u,(max 0 (u-w))^2 ∂LPP.uniformWeights := by
  let a := (1+w)/2
  let s := Icc a 1
  let B := ((1-w)/2)^2
  let F : ℝ → ℝ := fun u => (max 0 (u-w))^2
  have hμ : ∀ᵐ u ∂LPP.uniformWeights,u∈Icc (0:ℝ) 1 := by
    rw [←LPP.uniform_support];exact Measure.support_mem_ae
  have hi : Integrable F LPP.uniformWeights := by
    refine Integrable.of_bound ((measurable_const.max (measurable_id.sub measurable_const)).pow_const 2).aestronglyMeasurable 1 ?_
    filter_upwards [hμ] with u hu
    have h : 0≤max 0 (u-w) ∧ max 0 (u-w)≤1 := ⟨le_max_left ..,max_le (by norm_num) (by linarith [hu.2,hw.1])⟩
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    nlinarith only [h.1,h.2,mul_nonneg h.1 (show 0≤1-max 0 (u-w) by linarith)]
  have hs : MeasurableSet s := measurableSet_Icc
  have hiB : Integrable (s.indicator (fun _ => B)) LPP.uniformWeights := (integrable_const B).indicator hs
  have h : ∀ u, s.indicator (fun _ => B) u≤F u := by
    intro u
    by_cases hu : u∈s
    · rw [indicator_of_mem hu]
      have hlo : (1-w)/2≤u-w := by change a≤u ∧ u≤1 at hu;unfold a at hu;linarith [hu.1]
      have h0 : 0≤(1-w)/2 := by linarith [hw.2]
      unfold B F
      exact pow_le_pow_left₀ h0 (hlo.trans (le_max_right _ _)) 2
    · rw [indicator_of_notMem hu];exact sq_nonneg _
  have H := integral_mono hiB hi h
  rw [integral_indicator hs,integral_const] at H
  have hvol : LPP.uniformWeights.real s=1-a := by
    have hsub : s⊆Icc (0:ℝ) 1 := by
      intro u hu
      exact ⟨by have h := hu.1;unfold a at h;linarith [hw.1],hu.2⟩
    have hA : a≤1 := by unfold a;linarith [hw.2]
    unfold Measure.real LPP.uniformWeights
    rw [Measure.restrict_apply hs,inter_eq_left.mpr hsub]
    unfold s
    rw [Real.volume_Icc,ENNReal.toReal_ofReal (sub_nonneg.mpr hA)]
  have he : (LPP.uniformWeights.restrict s).real univ=LPP.uniformWeights.real s := by
    unfold Measure.real
    rw [Measure.restrict_apply_univ]
  rw [he,hvol,smul_eq_mul] at H
  calc
    _ = (1-a)*B := by unfold a B;ring
    _ ≤ _ := H

#print axioms uniform_increase_cube
end KpzJumpAudit.FiniteLPP
