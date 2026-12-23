import JumpUniformCommonTranslatedTraceWindow
import JumpActualVisitorWindow
import JumpVisitorTailAbsorb
import JumpUnrestrictedWindowFromFinite
import JumpActualWindowTranslate

set_option maxHeartbeats 1500000
noncomputable section
open Classical MeasureTheory Set Real LPP.Stationary LPP.Directional LPP.Shape LPP.Landscape LPP.Profile
namespace KpzJumpAudit.FiniteLPP

/-- The actual unrestricted stationary traces on the complete backward
cone of a padded terminal window obey the simultaneous score and
diameter bounds with no union over tilt or terminal. -/
theorem uniform_common_visitor_trace_bound (a e : ℝ) (hae : a≤e) (r : ℕ) (hr : 10≤r)
    (HS : ∀ d∈Icc a e,SharedStripBound LPP.uniformWeights d r)
    (Cw Bm : ℝ) (hCw : 0<Cw) (hBm : 0<Bm)
    (HW : ∀ d∈Icc a e,∀ T : ℕ,0<T→
      let μ := LPP.uniformWeights
      let b := intercept (simplex μ) d
      (timeWidth T (μ:Measure ℝᵒᵈ) b d ((r:ℝ)^4):ℝ)≤Cw*(timeScale T (μ:Measure ℝᵒᵈ) b d)^2)
    (m : ℕ) :
    ∃ γ C : ℝ,0<γ ∧ 0<C ∧ ∀ d∈Icc a e,∀ f₀ : UniformTilt Bm d,
      let μ := LPP.uniformWeights
      let b := intercept (simplex μ) d
      let K := (r:ℝ)^4
      let κ := (r:ℝ)^5/(16*(8*(r:ℝ)^2+1))
      ∀ (T : ℕ) (hT : 0<T) (t : ℤ) (L U : ℝ),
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
      U-L≤(m:ℝ)*W →
      (LPP.iid μ).real (visitorTraceBad slope f t T v L U b d A (R*W)
        ((8+κ)*z+z+(κ/4)*(R+1)))≤C*exp (-γ*√z) := by
  obtain ⟨γ,C,hγ,hC,H⟩ := uniform_common_translated_trace_window a e hae r hr HS Cw Bm hCw hBm HW
  let κ := (r:ℝ)^5/(16*(8*(r:ℝ)^2+1))
  have hrpos : 0<(r:ℝ) := by exact_mod_cast (show 0<r by omega)
  have hκ : 0<κ := by dsimp [κ]; positivity
  let α := 4*(8+κ+2)/κ+m+6
  have hα : 0<α := by dsimp [α]; positivity
  refine ⟨γ/2,α*C*(8/γ^2),by positivity,by positivity,?_⟩
  intro d hd f₀
  dsimp only
  intro T hT t L U z hz ι inst slope f lo hi horder hlo hhi hwidth
  let μ := LPP.uniformWeights
  let b := intercept (simplex μ) d
  let K := (r:ℝ)^4
  let A := timeScale T (μ:Measure ℝᵒᵈ) b d
  let W := timeWidth T (μ:Measure ℝᵒᵈ) b d K
  let c := preferredPos T (μ:Measure ℝᵒᵈ) b d
  let v := (c:ℝ)/T
  let R := 2*(8+κ+2)*z/κ+1/2
  let S := (8+κ)*z+z+(κ/4)*(R+1)
  have hμ0 : ∀ᵐ w ∂(μ:Measure ℝᵒᵈ),0≤OrderDual.ofDual w ∧ OrderDual.ofDual w≤1 := by
    change ∀ᵐ w ∂LPP.uniformWeights,w∈Icc (0:ℝ) 1
    rw [←LPP.uniform_conditionB.support];exact Measure.support_mem_ae
  letI hdual : IsProbabilityMeasure (μ:Measure ℝᵒᵈ) := inferInstanceAs (IsProbabilityMeasure μ)
  have hK : 1≤K := by
    have hh : (1:ℝ)≤r := by exact_mod_cast (show 1≤ r by omega)
    exact one_le_pow₀ hh
  have hW : 0<W := @timeWidth_pos T (μ:Measure ℝᵒᵈ) hdual hμ0 b d K hK
  have hR : 0≤R := by dsimp [R]; positivity [show 0<z by linarith]
  have hh := actual_visitor_window_bound slope f lo hi horder t T W m hW v L U b d A R S
     (C*exp (-γ*√z)) hR hwidth
     (fun j=>H d hd f₀ T hT j t z hz slope f lo hi horder hlo hhi)
  have hlin : 2*R+m+5≤α*z := by
    have hm : (0:ℝ)≤m := by positivity
    dsimp [R,α]
    have hlin' : (m+6:ℝ)≤(m+6)*z := by
      simpa using mul_le_mul_of_nonneg_left hz (show 0≤(m+6:ℝ) by positivity)
    calc
      _=4*(8+κ+2)/κ*z+(m+6) := by ring
      _≤4*(8+κ+2)/κ*z+(m+6)*z := add_le_add_right hlin' _
      _=_ := by ring
  refine hh.trans ?_
  calc
    _≤(α*z)*(C*exp (-γ*√z)) := mul_le_mul_of_nonneg_right hlin (by positivity)
    _=α*C*(z*exp (-γ*√z)) := by ring
    _≤α*C*((8/γ^2)*exp (-(γ/2)*√z)) :=
       mul_le_mul_of_nonneg_left (visitor_tail_absorb γ z hγ hz) (by positivity)
    _=_ := by ring

#print axioms uniform_common_visitor_trace_bound
end KpzJumpAudit.FiniteLPP
