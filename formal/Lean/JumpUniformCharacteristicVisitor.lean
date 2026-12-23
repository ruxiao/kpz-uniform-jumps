import JumpUniformCommonVisitorTraceBound
import JumpVisitorVelocity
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
theorem uniform_common_characteristic_visitor_bound (a e : ℝ) (hae : a≤ e) (r : ℕ) (hr : 10≤ r)
    (HS : ∀ d∈Icc a e,SharedStripBound LPP.uniformWeights d r)
    (Cw Bm : ℝ) (hCw : 0<Cw) (hBm : 0<Bm)
    (HW : ∀ d∈Icc a e,∀ T : ℕ,0<T→
      let μ := LPP.uniformWeights
      let b := intercept (simplex μ) d
      (timeWidth T (μ:Measure ℝᵒᵈ) b d ((r:ℝ)^4):ℝ)≤ Cw*(timeScale T (μ:Measure ℝᵒᵈ) b d)^2)
    (m : ℕ) :
    ∃ γ C D : ℝ,0<γ ∧ 0<C ∧ 0<D ∧ ∀ d∈Icc a e,∀ f₀ : UniformTilt Bm d,
      let μ := LPP.uniformWeights
      let b := intercept (simplex μ) d
      let K := (r:ℝ)^4
      let κ := (r:ℝ)^5/(16*(8*(r:ℝ)^2+1))
      ∀ (T : ℕ) (hT : 0<T) (t : ℤ) (L U : ℝ),
      ∀ z : ℝ,1≤ z →
      ∀ {ι : Type*} [Countable ι] (slope : ι→ℝ) (f : ∀ j,UniformTilt Bm (slope j))
        (lo hi : ι),
      let A := timeScale T (μ:Measure ℝᵒᵈ) b d
      let W := timeWidth T (μ:Measure ℝᵒᵈ) b d K
      (∀ j,slope lo≤ slope j ∧ slope j≤ slope hi) →
      |slope lo-d|≤ (κ/8)*A/W → |slope hi-d|≤ (κ/8)*A/W →
      let v := uniformContact d
      let R := 2*(8+κ+2)*z/κ+1/2
      U-L≤ (m:ℝ)*W →
      (LPP.iid μ).real (visitorTraceBad slope f t T v L U b d A ((R+D)*W)
        ((8+κ)*z+z+(κ/4)*(R+1)))≤ C*exp (-γ*√z) := by
  obtain ⟨D,hD,HD⟩ := uniform_preferred_contact_drift a e r hr HS
  let m' := m+2*⌈D⌉₊
  obtain ⟨γ,C,hγ,hC,H⟩ := uniform_common_visitor_trace_bound a e hae r hr HS Cw Bm hCw hBm HW m'
  refine ⟨γ,C,D,hγ,hC,hD,?_⟩
  intro d hd f₀
  dsimp only
  intro T hT t L U z hz ι inst slope f lo hi horder hlo hhi hwidth
  let μ := LPP.uniformWeights
  let b := intercept (simplex μ) d
  let K := (r:ℝ)^4
  let κ := (r:ℝ)^5/(16*(8*(r:ℝ)^2+1))
  let A := timeScale T (μ:Measure ℝᵒᵈ) b d
  let W := timeWidth T (μ:Measure ℝᵒᵈ) b d K
  let c := preferredPos T (μ:Measure ℝᵒᵈ) b d
  let v := (c:ℝ)/T
  let v' := uniformContact d
  let R := 2*(8+κ+2)*z/κ+1/2
  let S := (8+κ)*z+z+(κ/4)*(R+1)
  have hTv : 0< (T:ℝ) := by exact_mod_cast hT
  have hvel : |v-v'| *(T:ℝ)≤ D*W := by
    have h := HD d hd T hT
    change |(T:ℝ)*v'-c|≤ D*W at h
    calc
      _=|(v-v')*(T:ℝ)| := by rw [abs_mul,abs_of_nonneg hTv.le]
      _=|(c:ℝ)-(T:ℝ)*v'| := by congr 1;dsimp [v];field_simp <;> ring
      _=|(T:ℝ)*v'-c| := abs_sub_comm _ _
      _≤ _ := h
  let L' := L+(v'-v)*t-D*W
  let U' := U+(v'-v)*t+D*W
  have hwidth' : U'-L'≤ (m':ℝ)*W := by
    dsimp [L',U',m']
    push_cast
    have h := mul_le_mul_of_nonneg_right (Nat.le_ceil D) (show (0:ℝ)≤ W by positivity)
    linarith only [hwidth,h]
  have hh := visitor_velocity_bad_subset slope f t T W v v' L U b d A R S D hD.le hvel
  have hb := H d hd f₀ T hT t L' U' z hz slope f lo hi horder hlo hhi hwidth'
  exact (measureReal_mono hh (measure_ne_top _ _)).trans hb

#print axioms uniform_common_characteristic_visitor_bound
end KpzJumpAudit.FiniteLPP
