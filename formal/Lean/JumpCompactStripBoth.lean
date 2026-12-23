import JumpTerminalStrip
import JumpCompactStripExponential
import JumpSharedStrip

noncomputable section
open MeasureTheory Set LPP.Shape
namespace KpzJumpAudit.FiniteLPP

/-- Both parts of the strip penalty are now available in the same
finite iid model. Terminal reflection changes the arrival sum by
at most one, and hence only modifies the exponential prefactor. -/
theorem conditionB_bothStrip_exponential_bounded (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : LPP.ConditionB μ) (D : ℝ) (hD : 0≤D) :
    ∃ r : ℕ,10≤r ∧ ∀ d : ℝ,|LPP.Landscape.intercept (simplex μ) d|+|d|≤D →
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
          (normalizedTerminalStrip N T (μ : Measure ℝᵒᵈ) b d K κ x0 z)≤300*Real.exp (2*rate)*Real.exp (-rate*z) := by
  let hd : IsProbabilityMeasure (μ : Measure ℝᵒᵈ) := inferInstanceAs (IsProbabilityMeasure μ)
  obtain ⟨r,hr,H⟩ := conditionB_startStrip_exponential_bounded μ hμ D hD
  refine ⟨r,hr,?_⟩
  intro d hd'
  obtain ⟨hκ,hrate,hstart⟩ := H d hd'
  let b := LPP.Landscape.intercept (simplex μ) d
  let K := (r:ℝ)^4
  let η := (r:ℝ)^5
  let κ := η/(16*(8*(r:ℝ)^2+1))
  let rate := Real.log 100/(3*η)
  refine ⟨hκ,hrate,hstart,?_⟩
  intro N T hT hTN x0 z hz hx0 hpad
  let W := timeWidth T (μ : Measure ℝᵒᵈ) b d K
  let x1 := (N:ℝ)-(preferredPos T (μ : Measure ℝᵒᵈ) b d:ℝ)/T*T-(x0+W)
  let M := Measure.infinitePi (fun _ : Site N => (μ : Measure ℝᵒᵈ))
  change M.real (normalizedTerminalStrip N T (μ : Measure ℝᵒᵈ) b d K κ x0 z)≤300*Real.exp (2*rate)*Real.exp (-rate*z)
  have hμ' : ∀ᵐ w ∂(μ : Measure ℝᵒᵈ),0≤OrderDual.ofDual w ∧ OrderDual.ofDual w≤1 := by
    change ∀ᵐ w ∂μ,w∈Icc (0:ℝ) 1
    rw [← hμ.support];exact Measure.support_mem_ae
  by_cases hz2 : 2≤z
  · have h := @normalizedTerminal_to_start N T hTN (μ : Measure ℝᵒᵈ) hd hμ' b d K κ x0 z hx0 (by positivity)
    have h1 := hstart N T hT x1 (z-1) (by linarith) hpad.1 hpad.2
    have hcoef : 300*Real.exp (-rate*(z-1))≤300*Real.exp (2*rate)*Real.exp (-rate*z) := by
      rw [mul_assoc,← Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith only [hrate])) (by norm_num)
    exact (h.trans h1).trans hcoef
  · rw [mul_assoc,← Real.exp_add]
    have he : 1≤Real.exp (2*rate+-rate*z) := Real.one_le_exp (by nlinarith only [mul_nonneg hrate.le (show 0≤2-z by linarith)])
    exact (measureReal_le_one (μ := M)).trans (by linarith only [he])

theorem sharedStripBound_bounded (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : LPP.ConditionB μ)
    (D : ℝ) (hD : 0≤D) :
    ∃ r : ℕ,∀ d : ℝ,|LPP.Landscape.intercept (simplex μ) d|+|d|≤D → SharedStripBound μ d r := by
  obtain ⟨r,hr,H⟩ := conditionB_bothStrip_exponential_bounded μ hμ D hD
  exact ⟨r,fun d hd=>⟨hr,H d hd⟩⟩

#print axioms sharedStripBound_bounded
#print axioms conditionB_bothStrip_exponential_bounded
end KpzJumpAudit.FiniteLPP
