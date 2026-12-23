import JumpActualWidthShared
import JumpReverseVariance
import JumpUniformVarianceWidthShared
import JumpWidthComparisonShared

noncomputable section
open MeasureTheory Set LPP.Shape LPP.Landscape
namespace KpzJumpAudit.FiniteLPP

/-- All three actual scale estimates and the shape-width comparison
share a single r at every fixed interior Uniform direction. -/
theorem uniform_all_scales (v : ℝ) (hv : v∈Ioo (0:ℝ) 1) :
    ∃ r : ℕ, 10≤r ∧ SharedStripBound LPP.uniformWeights (deriv (simplex LPP.uniformWeights) v) r ∧ ∃ C₁ C₂ C₃ L U : ℝ,
      0<C₁ ∧ 0<C₂ ∧ 0<C₃ ∧ 0<L ∧ 0<U ∧
      let d := deriv (simplex LPP.uniformWeights) v
      let b := intercept (simplex LPP.uniformWeights) d
      let K := (r:ℝ)^4
      ∀ T : ℕ,0<T →
        let A := timeScale T (LPP.uniformWeights:Measure ℝᵒᵈ) b d
        let W := (timeWidth T (LPP.uniformWeights:Measure ℝᵒᵈ) b d K:ℝ)
        (T:ℝ)≤C₁*W*A^2 ∧ A^2≤C₂*W ∧ W≤C₃*A^2 ∧
        L*T*deficitWidth LPP.uniformWeights d (A/T)≤W ∧
        W≤U*T*deficitWidth LPP.uniformWeights d (A/T) := by
  let d := deriv (simplex LPP.uniformWeights) v
  obtain ⟨r,hs⟩ := sharedStripBound_exists LPP.uniformWeights LPP.uniform_conditionB d
  obtain ⟨C₁,hC₁,H₁⟩ := uniform_time_le_width_scale_sq_shared d r hs
  obtain ⟨C₂,hC₂,H₂⟩ := conditionB_scale_sq_le_width_shared LPP.uniformWeights LPP.uniform_conditionB d r hs
  obtain ⟨C₃,hC₃,H₃⟩ := uniform_timeWidth_upper_shared v hv r hs
  obtain ⟨L,U,hL,hU,H⟩ := conditionB_shape_width_comparison_shared LPP.uniformWeights LPP.uniform_conditionB d r hs
  exact ⟨r,hs.1,hs,C₁,C₂,C₃,L,U,hC₁,hC₂,hC₃,hL,hU,
    fun T hT => ⟨H₁ T,H₂ T,H₃ T hT,(H T hT).1,(H T hT).2⟩⟩


#print axioms uniform_all_scales
end KpzJumpAudit.FiniteLPP
