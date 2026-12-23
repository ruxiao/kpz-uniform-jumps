import JumpUniformCommonActualTraceWindow
import JumpUnrestrictedWindowFromFinite
import JumpActualWindowTranslate

set_option maxHeartbeats 1500000
noncomputable section
open Classical MeasureTheory Set Real LPP.Stationary LPP.Directional LPP.Shape LPP.Landscape LPP.Profile
namespace KpzJumpAudit.FiniteLPP

/-- The actual unrestricted stationary traces on the complete backward
cone of a padded terminal window obey the simultaneous score and
diameter bounds with no union over tilt or terminal. -/
theorem uniform_common_translated_trace_window (a e : ℝ) (hae : a≤e) (r : ℕ) (hr : 10≤r)
    (HS : ∀ d∈Icc a e,SharedStripBound LPP.uniformWeights d r)
    (Cw Bm : ℝ) (hCw : 0<Cw) (hBm : 0<Bm)
    (HW : ∀ d∈Icc a e,∀ T : ℕ,0<T→
      let μ := LPP.uniformWeights
      let b := intercept (simplex μ) d
      (timeWidth T (μ:Measure ℝᵒᵈ) b d ((r:ℝ)^4):ℝ)≤Cw*(timeScale T (μ:Measure ℝᵒᵈ) b d)^2) :
    ∃ γ C : ℝ,0<γ ∧ 0<C ∧ ∀ d∈Icc a e,∀ f₀ : UniformTilt Bm d,
      let μ := LPP.uniformWeights
      let b := intercept (simplex μ) d
      let K := (r:ℝ)^4
      let κ := (r:ℝ)^5/(16*(8*(r:ℝ)^2+1))
      ∀ (T : ℕ) (hT : 0<T) (j t : ℤ),
      ∀ z : ℝ,1≤z →
      ∀ {ι : Type*} [Countable ι] (slope : ι→ℝ) (f : ∀ j,UniformTilt Bm (slope j))
        (lo hi : ι),
      let A := timeScale T (μ:Measure ℝᵒᵈ) b d
      let W := timeWidth T (μ:Measure ℝᵒᵈ) b d K
      (∀ j,slope lo≤slope j ∧ slope j≤slope hi) →
      |slope lo-d|≤(κ/8)*A/W → |slope hi-d|≤(κ/8)*A/W →
      let c := preferredPos T (μ:Measure ℝᵒᵈ) b d
      let v := (c:ℝ)/T
      let R := 2*(8+κ+2)*z/κ+1/2
      (LPP.iid μ).real (traceWindowBad slope f j t W T v b d A (R*W)
        ((8+κ)*z+z+(κ/4)*(R+1)))≤C*exp (-γ*√z) := by
  obtain ⟨γ,C,hγ,hC,H⟩ := uniform_common_actual_trace_window a e hae r hr HS Cw Bm hCw hBm HW
  refine ⟨γ,C,hγ,hC,?_⟩
  intro d hd f₀
  dsimp only
  intro T hT j t z hz ι inst slope f lo hi horder hlo hhi
  let μ := LPP.uniformWeights
  let b := intercept (simplex μ) d
  let K := (r:ℝ)^4
  let κ := (r:ℝ)^5/(16*(8*(r:ℝ)^2+1))
  let A := timeScale T (μ:Measure ℝᵒᵈ) b d
  let W := timeWidth T (μ:Measure ℝᵒᵈ) b d K
  let c := preferredPos T (μ:Measure ℝᵒᵈ) b d
  let v := (c:ℝ)/T
  let R := 2*(8+κ+2)*z/κ+1/2
  let i := 3*T+16*r^2*W
  let P := 8*r^2*W+2*W+2*T
  let N := c+i+W+P
  obtain ⟨hTN,hpad,hi',hpadr⟩ := explicit_window_padding r T W c
  have H' := H d hd f₀ N T i hT hTN hpad hi' hpadr z hz slope f lo hi horder hlo hhi
  exact (actual_trace_window_translate slope f i c W T j t v b d A (R*W)
     ((8+κ)*z+z+(κ/4)*(R+1))).trans H'

#print axioms uniform_common_translated_trace_window
end KpzJumpAudit.FiniteLPP
