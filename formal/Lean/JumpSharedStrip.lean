import JumpBothStripExp

noncomputable section
open MeasureTheory Set LPP.Shape
namespace KpzJumpAudit.FiniteLPP

def SharedStripBound (μ : Measure ℝ) [IsProbabilityMeasure μ] (d : ℝ) (r : ℕ) : Prop :=
    10≤r ∧
      let b := LPP.Landscape.intercept (simplex μ) d
      let K := (r:ℝ)^4
      let η := (r:ℝ)^5
      let κ := η/(16*(8*(r:ℝ)^2+1))
      let rate := Real.log 100/(3*η)
      0<κ ∧ 0<rate ∧
      (∀ N T : ℕ, 0<T → ∀ x0 z : ℝ, 1≤z →
        (let W := timeWidth T (μ : Measure ℝᵒᵈ) b d K;8*(r:ℝ)^2*W+2*W+2*T≤x0) →
        (let W := timeWidth T (μ : Measure ℝᵒᵈ) b d K;x0+W≤(N:ℝ)-3*T-16*(r:ℝ)^2*W) →
        (Measure.infinitePi (fun _ : Site N => (μ : Measure ℝᵒᵈ))).real
          (normalizedStartStrip N T (μ : Measure ℝᵒᵈ) b d K κ x0 z)≤300*Real.exp (-rate*z)) ∧
      ∀ N T : ℕ, 0<T → T≤N → ∀ x0 z : ℝ, 1≤z → (T:ℝ)≤x0 →
      (let W := timeWidth T (μ : Measure ℝᵒᵈ) b d K
       let x1 := (N:ℝ)-(preferredPos T (μ : Measure ℝᵒᵈ) b d:ℝ)/T*T-(x0+W)
       8*(r:ℝ)^2*W+2*W+2*T≤x1 ∧ x1+W≤(N:ℝ)-3*T-16*(r:ℝ)^2*W) →
        (Measure.infinitePi (fun _ : Site N => (μ : Measure ℝᵒᵈ))).real
          (normalizedTerminalStrip N T (μ : Measure ℝᵒᵈ) b d K κ x0 z)≤300*Real.exp (2*rate)*Real.exp (-rate*z)

theorem sharedStripBound_exists (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : LPP.ConditionB μ) (d : ℝ) : ∃ r, SharedStripBound μ d r := conditionB_bothStrip_exponential μ hμ d

end KpzJumpAudit.FiniteLPP
