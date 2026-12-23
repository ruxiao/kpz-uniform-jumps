import JumpActualTiltState

noncomputable section
open Classical MeasureTheory Set Filter Topology LPP LPP.Shape LPP.Landscape LPP.Directional LPP.Stationary LPP.Profile
namespace KpzJumpAudit

/-- The antidiagonal profiles in two actual Busemann fields on the
same weights have ordered increments when the directions reverse. -/
theorem actual_direction_profile_order {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {v w : ℝ} (hv : v∈Ioo (0:ℝ) 1) (hw : w∈Ioo (0:ℝ) 1) (hvw : v≤w)
    {B C : BusemannField} (hB : BusemannLimit μ v B) (hC : BusemannLimit μ w C) :
    ∀ᵐ ω ∂iid μ, ∀ t i : ℤ,
      H t (actualTiltState C ω) (i+1)-H t (actualTiltState C ω) i≤
        H t (actualTiltState B ω) (i+1)-H t (actualTiltState B ω) i := by
  filter_upwards [actual_busemann_order hv hw hvw hB hC,
    actualTiltState_J_eq hv hB,actualTiltState_J_eq hw hC] with ω Hord HB HC t i
  rw [HC t i,HB t i]
  apply Hord
  unfold Northwest site
  simp only [Prod.fst_neg,Prod.snd_neg]
  omega

/-- Single full-measure event for a countable slope mesh: every
profile evolves with the same realized weights and every ordered
pair has ordered spatial increments simultaneously. -/
theorem actual_countable_tilt_joint {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {ι : Type*} [Countable ι] (d v p : ι→ℝ)
    (ν : ι→ProbabilityMeasure State) (B : ι→BusemannField)
    (hv : ∀ j,v j∈Ioo (0:ℝ) 1) (horder : ∀ j k,d j≤d k→v k≤v j)
    (hν : ∀ j,RecoveringLaw (iidLaw μ) (ν j)) (hrep : ∀ j,Represents μ (p j) (ν j) (B j))
    (hl : ∀ j,BusemannLimit μ (v j) (B j)) :
    (∀ j,MeasurePreserving (actualTiltState (B j)) (iid μ) ((ν j):Measure State)) ∧
    ∀ᵐ ω ∂iid μ,
      (∀ j t,H t (actualTiltState (B j) ω)=update (fun i=>ω (-(site i t)))
        (H (t-1) (actualTiltState (B j) ω))) ∧
      ∀ j k,d j≤d k→∀ t i : ℤ,
        H t (actualTiltState (B j) ω) (i+1)-H t (actualTiltState (B j) ω) i≤
          H t (actualTiltState (B k) ω) (i+1)-H t (actualTiltState (B k) ω) i := by
  refine ⟨fun j=>actualTiltState_preserving (hν j) (hrep j),?_⟩
  have Hup : ∀ᵐ ω ∂iid μ,∀ j t,H t (actualTiltState (B j) ω)=update
      (fun i=>ω (-(site i t))) (H (t-1) (actualTiltState (B j) ω)) := by
    rw [ae_all_iff]
    intro j
    exact actualTiltState_update (hν j) (hrep j)
  have Hop (j k : ι) : ∀ᵐ ω ∂iid μ,d j≤d k→∀ t i : ℤ,
      H t (actualTiltState (B j) ω) (i+1)-H t (actualTiltState (B j) ω) i≤
        H t (actualTiltState (B k) ω) (i+1)-H t (actualTiltState (B k) ω) i := by
    by_cases h : d j≤d k
    · exact (actual_direction_profile_order (hv k) (hv j) (horder j k h) (hl k) (hl j)).mono fun _ H _=>H
    · exact Filter.Eventually.of_forall fun _ H=>False.elim (h H)
  have Hord : ∀ᵐ ω ∂iid μ,∀ j k,d j≤d k→∀ t i : ℤ,
      H t (actualTiltState (B j) ω) (i+1)-H t (actualTiltState (B j) ω) i≤
        H t (actualTiltState (B k) ω) (i+1)-H t (actualTiltState (B k) ω) i := by
    rw [ae_all_iff]
    intro j
    rw [ae_all_iff]
    exact Hop j
  exact Hup.and Hord

#print axioms actual_direction_profile_order
#print axioms actual_countable_tilt_joint
end KpzJumpAudit
