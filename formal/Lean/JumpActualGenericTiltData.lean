import JumpActualCountableSlopes
import JumpActualTiltBarrierGeneric

noncomputable section
open Classical MeasureTheory Set Real LPP LPP.Shape LPP.Landscape LPP.Directional LPP.Stationary LPP.Profile
namespace KpzJumpAudit.FiniteLPP

structure ActualTiltData (μ : Measure ℝ) [IsProbabilityMeasure μ] (C d : ℝ) where
  v : ℝ
  p : ℝ
  ν : ProbabilityMeasure State
  B : BusemannField
  interior : v∈Ioo (0:ℝ) 1
  slope_eq : slope μ p=d
  law : RecoveringLaw (iidLaw μ) ν
  rep : Represents μ p ν B
  buse : BusemannLimit μ v B
  moment : MaxBound μ p ν C

def ActualTiltData.profile {μ : Measure ℝ} [IsProbabilityMeasure μ] {C d : ℝ} (f : ActualTiltData μ C d) (t : ℤ) (ω : Environment) : Row :=
  H t (actualTiltState f.B ω)

theorem actual_tilt_data_pair {μ : Measure ℝ} [IsProbabilityMeasure μ] {C d e : ℝ}
    (f : ActualTiltData μ C d) (g : ActualTiltData μ C e) (h : g.v≤f.v) :
    ∀ᵐ ω ∂iid μ, ∀ t i : ℤ,
      f.profile t ω (i+1)-f.profile t ω i≤g.profile t ω (i+1)-g.profile t ω i :=
  actual_direction_profile_order g.interior f.interior h g.buse f.buse

theorem actual_tilt_data_endpoint_barrier (C D α : ℝ) (hC : 0<C) (hD : 0<D) (hα : 0<α) :
    ∃ c K : ℝ,0<c ∧ 0<K ∧ ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] (d : ℝ)
      (f : ActualTiltData μ C d) (t i : ℤ) (w : ℕ) (A z : ℝ),0<w→Real.sqrt (w:ℝ)≤D*A→1≤z→
      (iid μ).real {ω | ∃ j : ℤ,z*A+α*A/w*|(j:ℝ)-i|<
        |f.profile t ω j-f.profile t ω i-d*((j:ℝ)-i)|}≤K*Real.exp (-c*Real.sqrt z) := by
  obtain ⟨c,K,hc,hK,H⟩ := actual_tilt_endpoint_barrier_generic C D α hC hD hα
  refine ⟨c,K,hc,hK,?_⟩
  intro μ inst d f t i w A z hw hwA hz
  exact H μ f.ν f.B f.p d f.law f.rep f.moment f.slope_eq t i w A z hw hwA hz

#print axioms actual_tilt_data_pair
#print axioms actual_tilt_data_endpoint_barrier
end KpzJumpAudit.FiniteLPP
