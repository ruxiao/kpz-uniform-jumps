import JumpActualTiltTranslate
import JumpBirthCopy
import LPP.Profile.Stationary

noncomputable section
open Classical MeasureTheory Set Filter Topology LPP LPP.Shape LPP.Landscape LPP.Directional LPP.Stationary LPP.Profile
namespace KpzJumpAudit

theorem actualTiltState_translate {μ : Measure ℝ} [IsProbabilityMeasure μ] {v : ℝ}
    (hv : v∈Ioo (0:ℝ) 1) {B : BusemannField} (hB : BusemannLimit μ v B) (z : Site) :
    ∀ᵐ ω ∂iid μ, actualTiltState B (translate z ω)=Stationary.shift z (actualTiltState B ω) := by
  filter_upwards [actual_busemann_translate hv hB z,actual_busemann_cocycle hv hB] with ω H HC
  funext x
  apply Prod.ext
  · change B (translate z ω) x 0=B ω (x+z) 0-B ω z 0
    rw [H x 0,zero_add]
    linarith [HC (x+z) z 0]
  · rfl

theorem actual_rowParent_translate {μ : Measure ℝ} [IsProbabilityMeasure μ] {v : ℝ}
    (hv : v∈Ioo (0:ℝ) 1) {B : BusemannField} (hB : BusemannLimit μ v B) (a b : ℤ) :
    ∀ᵐ ω ∂iid μ,∀ t x : ℤ,
      rowParent (H t (actualTiltState B (translate (-(site a b)) ω))) x+a=
        rowParent (H (t+b) (actualTiltState B ω)) (x+a) := by
  filter_upwards [actualTiltState_translate hv hB (-(site a b))] with ω Hw t x
  rw [Hw]
  unfold rowParent
  rw [H_shift,H_shift,show x-1+a=x+a-1 by omega]
  simp only [sub_lt_sub_iff_right]
  split <;> omega

#print axioms actualTiltState_translate
#print axioms actual_rowParent_translate
end KpzJumpAudit
