import JumpSharedStrip
import JumpActualWidthSameStrip

noncomputable section
open MeasureTheory Set LPP.Shape LPP.Landscape
namespace KpzJumpAudit.FiniteLPP

theorem uniform_timeWidth_upper_shared (v : ℝ) (hv : v∈Ioo (0:ℝ) 1) (r : ℕ)
    (H : SharedStripBound LPP.uniformWeights (deriv (simplex LPP.uniformWeights) v) r) :
    ∃ C : ℝ,0<C ∧ ∀ T : ℕ,0<T →
      let d := deriv (simplex LPP.uniformWeights) v
      let b := intercept (simplex LPP.uniformWeights) d
      let K := (r:ℝ)^4
      let A := timeScale T (LPP.uniformWeights:Measure ℝᵒᵈ) b d
      let W := timeWidth T (LPP.uniformWeights:Measure ℝᵒᵈ) b d K
      (W:ℝ)≤C*A^2 := by
  obtain ⟨hr,hκ,hrate,hstart,hterm⟩ := H
  obtain ⟨C,hC,HC⟩ := endpoint_attachment_mean_of_strip LPP.uniformWeights LPP.uniform_conditionB
    (deriv (simplex LPP.uniformWeights) v) r ((r:ℝ)^5/(16*(8*(r:ℝ)^2+1))) (Real.log 100/(3*(r:ℝ)^5))
    hκ hrate hstart
  exact uniform_timeWidth_upper_from_attachment v hv r C hC HC

#print axioms uniform_timeWidth_upper_shared
end KpzJumpAudit.FiniteLPP
