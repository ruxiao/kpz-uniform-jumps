import JumpCompactStripBoth
import JumpCompactVarianceWidth
import JumpCompactReverseVariance
import JumpCompactWidthUpperShared
import JumpCompactWidthComparison

noncomputable section
open MeasureTheory Set LPP.Shape LPP.Landscape
namespace KpzJumpAudit.FiniteLPP

/-- Common actual Uniform scales on an entire compact slope interval.
All constants are chosen before the slope and time are selected. -/
theorem uniform_all_scales_compact (a e : ℝ) (hae : a≤e) :
    ∃ r : ℕ,10≤r ∧ (∀ d∈Icc a e,SharedStripBound LPP.uniformWeights d r) ∧
    ∃ C₁ C₂ C₃ L U : ℝ,0<C₁ ∧ 0<C₂ ∧ 0<C₃ ∧ 0<L ∧ 0<U ∧
      ∀ v∈Ioo (0:ℝ) 1,
      let d := deriv (simplex LPP.uniformWeights) v
      d∈Icc a e →
      let b := intercept (simplex LPP.uniformWeights) d
      let K := (r:ℝ)^4
      ∀ T : ℕ,0<T →
        let A := timeScale T (LPP.uniformWeights:Measure ℝᵒᵈ) b d
        let W := (timeWidth T (LPP.uniformWeights:Measure ℝᵒᵈ) b d K:ℝ)
        (T:ℝ)≤C₁*W*A^2 ∧ A^2≤C₂*W ∧ W≤C₃*A^2 ∧
        L*T*deficitWidth LPP.uniformWeights d (A/T)≤W ∧ W≤U*T*deficitWidth LPP.uniformWeights d (A/T) := by
  let μ := LPP.uniformWeights
  let hμ := LPP.uniform_conditionB
  obtain ⟨D,B,hD,hB,HB⟩ := compact_slope_plane_bounds μ hμ a e
  obtain ⟨r,H⟩ := sharedStripBound_bounded μ hμ D hD
  have hr : 10≤r := (H a (HB a ⟨le_rfl,hae⟩).1).1
  have hs (d : ℝ) (hd : d∈Icc a e) : SharedStripBound μ d r := H d (HB d hd).1
  obtain ⟨C₁,hC₁,H₁⟩ := uniform_time_le_width_scale_sq_bounded D hD r hr H
  obtain ⟨C₂,hC₂,H₂⟩ := conditionB_scale_sq_le_width_bounded μ hμ D hD r hr H
  obtain ⟨C₃,hC₃,H₃⟩ := uniform_timeWidth_upper_compact a e hae r hr hs
  obtain ⟨L,U,hL,hU,H₄⟩ := conditionB_shape_width_comparison_uniform μ hμ (Icc a e) r hr hs B hB
    (fun d hd=> (HB d hd).2)
  refine ⟨r,hr,hs,C₁,C₂,C₃,L,U,hC₁,hC₂,hC₃,hL,hU,?_⟩
  intro v hv
  dsimp only
  intro hd T hT
  exact ⟨H₁ _ (HB _ hd).1 T,H₂ _ (HB _ hd).1 T,H₃ v hv hd T hT,(H₄ _ hd T hT).1,(H₄ _ hd T hT).2⟩

#print axioms uniform_all_scales_compact
end KpzJumpAudit.FiniteLPP
