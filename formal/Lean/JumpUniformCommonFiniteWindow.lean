import JumpCenterWindowBad
import JumpActualWindowBellman
import JumpActualTiltCommonBarrier

set_option maxHeartbeats 1500000
noncomputable section
open Classical MeasureTheory Set Real LPP.Stationary LPP.Directional LPP.Shape LPP.Landscape LPP.Profile
namespace KpzJumpAudit.FiniteLPP

/-- §3.3 simultaneous finite terminal-window event for countable nearby
tilts on the same actual iid Uniform environment. The center state
provides the competitor; all tilted profiles use the identical array
and common centered price, so there is no union over tilt indices. -/
theorem uniform_common_finite_window (a e : ℝ) (hae : a≤e) (r : ℕ) (hr : 10≤r)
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
      (LPP.iid μ).real {ω | ∃ j,¬ancestorWindowBound hTN (μ:Measure ℝᵒᵈ) b d K κ z hpad
        (actualRect N ω) (actualWindowInput (fun t=>(f j).profile t ω) d i)}≤C*exp (-γ*√z) := by
  let μ := LPP.uniformWeights
  let K := (r:ℝ)^4
  let κ := (r:ℝ)^5/(16*(8*(r:ℝ)^2+1))
  have hr' : (0:ℝ)<r := by exact_mod_cast (show 0<r by omega)
  have hκ : 0<κ := by unfold κ;positivity
  obtain ⟨γ₀,C₀,hγ₀,hC₀,Hcenter⟩ := uniform_center_window_inputs_compact a e hae r hr HS Cw hCw HW Bm hBm
  obtain ⟨γ₁,C₁,hγ₁,hC₁,Hcommon⟩ := actual_uniform_tilt_common_barrier Bm (√Cw) (κ/8) hBm (sqrt_pos.mpr hCw) (by positivity)
  let γ := min γ₀ γ₁
  refine ⟨γ,C₀+C₁,lt_min hγ₀ hγ₁,by positivity,?_⟩
  intro d hd f₀
  dsimp only
  intro N T i hT hTN hpad hi hpadr z hz ι inst slope f lo hix
  intro horder hlo hhi
  let b := intercept (simplex μ) d
  let p := label μ d
  have hp : p-b=d := by unfold p b;rw [←price_label LPP.uniform_conditionB d];exact slope_label LPP.uniform_conditionB d
  let A := timeScale T (μ:Measure ℝᵒᵈ) b d
  let W := timeWidth T (μ:Measure ℝᵒᵈ) b d K
  have hμ0 : ∀ᵐ w ∂(μ:Measure ℝᵒᵈ),0≤OrderDual.ofDual w ∧ OrderDual.ofDual w≤1 := by
    change ∀ᵐ w ∂μ,w∈Icc (0:ℝ) 1
    rw [←LPP.uniform_conditionB.support];exact Measure.support_mem_ae
  letI hdual : IsProbabilityMeasure (μ:Measure ℝᵒᵈ) := inferInstanceAs (IsProbabilityMeasure μ)
  have hK : 1≤K := one_le_pow₀ (by exact_mod_cast (show 1≤r by omega))
  have hW : 0<W := @timeWidth_pos T (μ:Measure ℝᵒᵈ) hdual hμ0 b d K hK
  have hA : 0<A := (by norm_num : (0:ℝ)<1).trans_le (timeScale_ge_one T _ b d)
  have hWA : √(W:ℝ)≤√Cw*A := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt hCw.le]
    exact HW d hd T hT
  let s₀ := actualTiltState f₀.B
  let E := centerWindowBad hTN (show i+T≤N by omega) (μ:Measure ℝᵒᵈ) p b K κ z
  let G : Set Environment := {ω | ∃ (j : ι) (x : ℤ),
      z*A+(κ/8+κ/8)*A/W*|(x:ℝ)-i| < |(f j).profile 0 ω x-(f j).profile 0 ω i-d*((x:ℝ)-i)|}
  have hpres := actualTiltState_preserving f₀.law f₀.rep
  have hE : (LPP.iid μ).real (s₀ ⁻¹' E)≤C₀*exp (-γ₀*√z) := by
    have hpre := congrArg ENNReal.toReal (hpres.measure_preimage (centerWindowBad_measurable hTN (show i+T≤N by omega) (μ:Measure ℝᵒᵈ) p b K κ z).nullMeasurableSet)
    change (LPP.iid μ).real (s₀ ⁻¹' E)=(f₀.ν:Measure State).real E at hpre
    rw [hpre]
    have hbound := centerWindowBad_bound hTN (show i+T≤N by omega) (μ:Measure ℝᵒᵈ) p b K κ z f₀.ν
    have hc := Hcenter d hd f₀.ν f₀.law f₀.moment N T i hT hTN hpad hi hpadr z hz
    dsimp only at hbound hc
    rw [hp] at hbound
    exact hbound.trans hc
  have hG : (LPP.iid μ).real G≤C₁*exp (-γ₁*√z) :=
    Hcommon slope f lo hix d (κ/8) 0 i W A z hW hWA hz (by positivity) horder hlo hhi
  have hsub : {ω | ∃ j,¬ancestorWindowBound hTN (μ:Measure ℝᵒᵈ) b d K κ z hpad
        (actualRect N ω) (actualWindowInput (fun t=>(f j).profile t ω) d i)}≤ᵐ[LPP.iid μ] s₀ ⁻¹' E∪G := by
    filter_upwards [hpres.quasiMeasurePreserving.ae f₀.law.localRule] with ω Hrule hω
    by_contra! hn
    obtain ⟨j,hj⟩ := hω
    have hnotE : s₀ ω∉E := fun h=>hn (Or.inl h)
    have hnotG : ω∉G := fun h=>hn (Or.inr h)
    let Z := actualWindowInput (fun t=>(f j).profile t ω) d i
    have hZ : ∀ x : ℕ,|Z x|/A≤z+(κ/4)*|(x:ℝ)-i|/W := by
      intro x
      have H : |Z x|≤z*A+(κ/8+κ/8)*A/W*|(x:ℝ)-i| :=
        le_of_not_gt fun h=>hnotG ⟨j,x,h⟩
      apply (div_le_iff₀ hA).mpr
      convert H using 1 <;> field_simp <;> ring
    have hgood := centerWindowBad_good hT hTN (μ:Measure ℝᵒᵈ) p b K κ z hκ hz
      (by rw [hp];exact hW) hi (by rw [hp];exact hpad) (s₀ ω) Hrule hnotE Z
      (by rw [hp];exact hZ)
    simp only [hp] at hgood
    exact hj (by rw [actualRect_eq N ω f₀.B];exact hgood)
  have H := ENNReal.toReal_mono (measure_ne_top (LPP.iid μ) _) (measure_mono_ae hsub)
  apply H.trans
  have hExp (a : ℝ) (ha : γ≤a) : exp (-a*√z)≤exp (-γ*√z) := by
    apply Real.exp_le_exp.mpr
    linarith [mul_le_mul_of_nonneg_right ha (sqrt_nonneg z)]
  calc
    _≤(LPP.iid μ).real (s₀ ⁻¹' E)+(LPP.iid μ).real G := measureReal_union_le _ _
    _≤C₀*exp (-γ*√z)+C₁*exp (-γ*√z) := add_le_add
      (hE.trans (mul_le_mul_of_nonneg_left (hExp _ (min_le_left _ _)) hC₀.le))
      (hG.trans (mul_le_mul_of_nonneg_left (hExp _ (min_le_right _ _)) hC₁.le))
    _=_ := by ring

#print axioms uniform_common_finite_window
end KpzJumpAudit.FiniteLPP
