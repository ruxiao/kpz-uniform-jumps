import JumpActualTiltFamily
import JumpActualTiltBarrierGeneric

noncomputable section
open Classical MeasureTheory Set Real LPP LPP.Shape LPP.Landscape LPP.Directional LPP.Stationary LPP.Profile
open scoped ENNReal
namespace KpzJumpAudit.FiniteLPP

theorem actual_uniform_tilt_increment_moment {C d : ℝ} (f : UniformTilt C d) (t : ℤ) :
    let X := fun i ω=>f.profile t ω i-d*(i:ℝ)
    ∀ r : ℝ,1≤r→∀ (i : ℤ) (k : ℕ),0<k→
      eLpNorm (X (i+k)-X i) (ENNReal.ofReal r) (iid LPP.uniformWeights)≤
        ENNReal.ofReal (C*r*Real.sqrt (k:ℝ)) := by
  exact actual_tilt_increment_moment f.law f.rep f.moment (slope_label LPP.uniform_conditionB d) t

/-- Endpoint profile barrier on the *original iid environment*;
uniform in time, slope (with the same moment constant), spatial
anchor and scale. No independence between endpoint fields is used. -/
theorem actual_uniform_tilt_endpoint_barrier (C D α : ℝ) (hC : 0<C) (hD : 0<D) (hα : 0<α) :
    ∃ c K : ℝ,0<c ∧ 0<K ∧ ∀ d : ℝ,∀ f : UniformTilt C d,∀ t i : ℤ,
      ∀ (w : ℕ) (A z : ℝ),0<w→Real.sqrt (w:ℝ)≤D*A→1≤z→
      (iid LPP.uniformWeights).real
        {ω | ∃ j : ℤ,z*A+α*A/w*|(j:ℝ)-i| < |f.profile t ω j-f.profile t ω i-d*((j:ℝ)-i)|}≤
          K*Real.exp (-c*Real.sqrt z) := by
  obtain ⟨c,K,hc,hK,H⟩ := actual_tilt_endpoint_barrier_generic C D α hC hD hα
  refine ⟨c,K,hc,hK,?_⟩
  intro d f t i w A z hw hwA hz
  exact H LPP.uniformWeights f.ν f.B (label LPP.uniformWeights d) d f.law f.rep f.moment (slope_label LPP.uniform_conditionB d) t i w A z hw hwA hz

#print axioms actual_uniform_tilt_increment_moment
#print axioms actual_uniform_tilt_endpoint_barrier
end KpzJumpAudit.FiniteLPP
