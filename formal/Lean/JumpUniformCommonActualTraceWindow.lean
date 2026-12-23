import JumpUniformCommonFiniteWindow
import JumpUnrestrictedWindowFromFinite

set_option maxHeartbeats 1500000
noncomputable section
open Classical MeasureTheory Set Real LPP.Stationary LPP.Directional LPP.Shape LPP.Landscape LPP.Profile
namespace KpzJumpAudit.FiniteLPP

/-- The actual unrestricted stationary traces on the complete backward
cone of a padded terminal window obey the simultaneous score and
diameter bounds with no union over tilt or terminal. -/
theorem uniform_common_actual_trace_window (a e : ℝ) (hae : a≤e) (r : ℕ) (hr : 10≤r)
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
      ∀ (N T i : ℕ) (hT : 0<T) (hTN : T≤N)
        (hpad : i+preferredPos T (μ:Measure ℝᵒᵈ) b d+timeWidth T (μ:Measure ℝᵒᵈ) b d K+T≤N),
        T≤ i →
        (let W := timeWidth T (μ:Measure ℝᵒᵈ) b d K
         let x1 := (N:ℝ)-preferredPos T (μ:Measure ℝᵒᵈ) b d-(i+W)
         8*(r:ℝ)^2*W+2*W+2*T≤ x1 ∧ x1+W≤(N:ℝ)-3*T-16*(r:ℝ)^2*W) →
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
      (LPP.iid μ).real {ω | ∃ j,∃ x : ℕ,i+c≤ x ∧ x≤ i+c+W ∧
        let F := fun t=>(f j).profile t ω
        ¬((∀ u w : ℕ,u≤T→w≤T→ |((backTrace F (T-u) T x:ℝ)-v*u)-
          ((backTrace F (T-w) T x:ℝ)-v*w)|≤R*W) ∧
          |actualTraceScore ω F b d T T x|/A≤(8+κ)*z+z+(κ/4)*(R+1))}≤C*exp (-γ*√z) := by
  obtain ⟨γ,C,hγ,hC,H⟩ := uniform_common_finite_window a e hae r hr HS Cw Bm hCw hBm HW
  refine ⟨γ,C,hγ,hC,?_⟩
  intro d hd f₀
  dsimp only
  intro N T i hT hTN hpad hi hpadr z hz ι inst slope f lo hix horder hlo hhi
  let μ := LPP.uniformWeights
  let b := intercept (simplex μ) d
  let K := (r:ℝ)^4
  let κ := (r:ℝ)^5/(16*(8*(r:ℝ)^2+1))
  let A := timeScale T (μ:Measure ℝᵒᵈ) b d
  let W := timeWidth T (μ:Measure ℝᵒᵈ) b d K
  let c := preferredPos T (μ:Measure ℝᵒᵈ) b d
  let v := (c:ℝ)/T
  let R := 2*(8+κ+2)*z/κ+1/2
  let E : Set Environment := {ω | ∃ j,¬ancestorWindowBound hTN (μ:Measure ℝᵒᵈ) b d K κ z hpad
        (actualRect N ω) (actualWindowInput (fun t=>(f j).profile t ω) d i)}
  have hE : (LPP.iid μ).real E≤C*exp (-γ*√z) :=
    H d hd f₀ N T i hT hTN hpad hi hpadr z hz slope f lo hix horder hlo hhi
  have hupdate : ∀ᵐ ω ∂LPP.iid μ,∀ j t,(f j).profile t ω=
      update (fun i=>ω (-(LPP.site i t))) ((f j).profile (t-1) ω) := by
    rw [ae_all_iff]
    intro j
    exact actualTiltState_update (f j).law (f j).rep
  have hsub : {ω | ∃ j,∃ x : ℕ,i+c≤ x ∧ x≤ i+c+W ∧
        let F := fun t=>(f j).profile t ω
        ¬((∀ u w : ℕ,u≤T→w≤T→ |((backTrace F (T-u) T x:ℝ)-v*u)-
          ((backTrace F (T-w) T x:ℝ)-v*w)|≤R*W) ∧
          |actualTraceScore ω F b d T T x|/A≤(8+κ)*z+z+(κ/4)*(R+1))}≤ᵐ[LPP.iid μ] E := by
    filter_upwards [hupdate] with ω hU hω
    obtain ⟨j,x,hx,hx',hbad⟩ := hω
    by_contra hnot
    have hj : ancestorWindowBound hTN (μ:Measure ℝᵒᵈ) b d K κ z hpad
        (actualRect N ω) (actualWindowInput (fun t=>(f j).profile t ω) d i) :=
      not_not.mp fun h=>hnot ⟨j,h⟩
    exact hbad (actual_window_bound_from_finite hTN (μ:Measure ℝᵒᵈ) b d K κ z hpad hi ω
      (fun t=>(f j).profile t ω) (hU j) hj x hx hx')
  exact (ENNReal.toReal_mono (measure_ne_top (LPP.iid μ) E) (measure_mono_ae hsub)).trans hE

#print axioms uniform_common_actual_trace_window
end KpzJumpAudit.FiniteLPP
