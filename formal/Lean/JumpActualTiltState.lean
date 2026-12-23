import JumpCommonLayerDirection
import LPP.Profile.Realization

noncomputable section
open Classical MeasureTheory Set Filter Topology LPP LPP.Shape LPP.Landscape LPP.Directional LPP.Stationary LPP.Profile
namespace KpzJumpAudit

/-- Recover the actual stationary state as a measurable function of
the original iid weight field. This is not a fresh sample at each tilt. -/
def actualTiltState (B : BusemannField) (ω : Environment) : State :=
  fun x => (B ω x 0,ω x)

theorem actualTiltState_measurable (B : BusemannField) (hB : Measurable B) :
    Measurable (actualTiltState B) :=
  Measurable.of_eval fun x =>
    ((measurable_pi_apply 0).comp ((measurable_pi_apply x).comp hB)).prodMk (measurable_pi_apply x)

theorem actualTiltState_preserving {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {ν : ProbabilityMeasure State} {B : BusemannField} {p : ℝ}
    (hν : RecoveringLaw (iidLaw μ) ν) (hB : Represents μ p ν B) :
    MeasurePreserving (actualTiltState B) (iid μ) (ν:Measure State) := by
  have hw := hν.weights_preserving (μ:=μ) rfl
  refine ⟨actualTiltState_measurable B hB.1,?_⟩
  rw [←hw.map_eq,Measure.map_map (actualTiltState_measurable B hB.1) hw.measurable]
  refine Eq.trans (Measure.map_congr ?_) (hν.preserving 0).map_eq
  filter_upwards [hB.2.1] with s hs
  funext x
  simp only [Function.comp_apply,actualTiltState,shift,add_zero,hs]

theorem actual_busemann_cocycle {μ : Measure ℝ} [IsProbabilityMeasure μ] {v : ℝ}
    (hv : v∈Ioo (0:ℝ) 1) {B : BusemannField} (hB : BusemannLimit μ v B) :
    ∀ᵐ ω ∂iid μ, ∀ x y z : Site,B ω x y+B ω y z=B ω x z := by
  filter_upwards [hB] with ω H
  intro x y z
  have hx := H x y (layerTarget v) (layerTarget_direction v hv)
  have hy := H y z (layerTarget v) (layerTarget_direction v hv)
  have hz := H x z (layerTarget v) (layerTarget_direction v hv)
  refine tendsto_nhds_unique ((hx.add hy).congr fun n=>?_ ) hz
  ring

/-- Common-noise Bellman update, simultaneous in all layers, holds
almost surely for each fixed law pulled back to the original weights. -/
theorem actualTiltState_update {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {ν : ProbabilityMeasure State} {B : BusemannField} {p : ℝ}
    (hν : RecoveringLaw (iidLaw μ) ν) (hB : Represents μ p ν B) :
    ∀ᵐ ω ∂iid μ, ∀ t, H t (actualTiltState B ω)=
      update (fun i=>ω (-(site i t))) (H (t-1) (actualTiltState B ω)) := by
  have hp := actualTiltState_preserving hν hB
  have h := hp.quasiMeasurePreserving.ae (H_update hν)
  filter_upwards [h] with ω Hω t
  exact Hω t

theorem actualTiltState_J_eq {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {v : ℝ} (hv : v∈Ioo (0:ℝ) 1) {B : BusemannField} (hB : BusemannLimit μ v B) :
    ∀ᵐ ω ∂iid μ, ∀ (t i : ℤ),H t (actualTiltState B ω) (i+1)-H t (actualTiltState B ω) i=
      B ω (-(site (i+1) t)) (-(site i t)) := by
  filter_upwards [actual_busemann_cocycle hv hB] with ω hω t i
  unfold H increment height actualTiltState
  have h := hω (-(site (i+1) t)) (-(site i t)) 0
  linarith

#print axioms actualTiltState_preserving
#print axioms actualTiltState_update
#print axioms actualTiltState_J_eq
end KpzJumpAudit
