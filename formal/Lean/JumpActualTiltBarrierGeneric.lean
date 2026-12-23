import JumpActualTiltMoment
import JumpCompactInputBarrier

noncomputable section
open Classical MeasureTheory Set Real LPP LPP.Shape LPP.Landscape LPP.Directional LPP.Stationary LPP.Profile
namespace KpzJumpAudit.FiniteLPP

/-- Uniform endpoint barrier for actual profiles as measurable
functions of the original iid array. Constants depend only on the
common moment bound, scale comparison and barrier slope. -/
theorem actual_tilt_endpoint_barrier_generic (C D α : ℝ) (hC : 0<C) (hD : 0<D) (hα : 0<α) :
    ∃ c K : ℝ,0<c ∧ 0<K ∧ ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ]
      (ν : ProbabilityMeasure State) (B : BusemannField) (p d : ℝ)
      (hν : RecoveringLaw (iidLaw μ) ν) (hrep : Represents μ p ν B)
      (hmax : MaxBound μ p ν C) (hd : slope μ p=d) (t i : ℤ)
      (w : ℕ) (A z : ℝ),0<w→Real.sqrt (w:ℝ)≤D*A→1≤z→
      (iid μ).real {ω | ∃ j : ℤ,z*A+α*A/w*|(j:ℝ)-i|<
        |H t (actualTiltState B ω) j-H t (actualTiltState B ω) i-d*((j:ℝ)-i)|}≤K*Real.exp (-c*Real.sqrt z) := by
  obtain ⟨c,K,hc,hK,HB⟩ := general_input_barrier_uniform (Ω:=Environment) C D α hC hD hα
  refine ⟨c,K,hc,hK,?_⟩
  intro μ inst ν B p d hν hrep hmax hd t i w A z hw hwA hz
  let X := fun j ω=>H t (actualTiltState B ω) j-d*(j:ℝ)
  have hwa : 0<A := pos_of_mul_pos_right ((Real.sqrt_pos.mpr (by exact_mod_cast hw : (0:ℝ)<w)).trans_le hwA) hD.le
  apply (measureReal_mono (μ:=iid μ) ?_).trans (HB (iid μ) X (actual_tilt_increment_moment hν hrep hmax hd t) i w A z hw hwA hz)
  rintro ω ⟨j,hj⟩
  refine ⟨j,?_⟩
  change z < |X j ω-X i ω|/A-α*|(j:ℝ)-i|/w
  have he : X j ω-X i ω=H t (actualTiltState B ω) j-H t (actualTiltState B ω) i-d*((j:ℝ)-i) := by unfold X;ring
  rw [he]
  apply (lt_sub_iff_add_lt).2
  apply (lt_div_iff₀ hwa).2
  convert hj using 1 <;> ring

#print axioms actual_tilt_endpoint_barrier_generic
end KpzJumpAudit.FiniteLPP
