import JumpActualCountableSlopes
import JumpStationaryNoTies
import JumpBirthCopy

noncomputable section
open Classical MeasureTheory Set LPP LPP.Shape LPP.Landscape LPP.Directional LPP.Stationary LPP.Profile
namespace KpzJumpAudit

theorem conditionB_no_atom {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : ConditionB μ) (x : ℝ) :
    μ {x}=0 := by
  obtain ⟨f,η,hη,hf,hf0,he,hLp⟩ := hμ.density
  rw [he]
  exact withDensity_absolutelyContinuous _ _ (measure_singleton x)

/-- Exact strict birth-or-copy identity (4.1), simultaneous over all
sites, times and ordered cells of any countable actual tilt mesh.
The common noise cancels; ties are excluded by nonatomic fresh noise
and the true independent stationary profile law. -/
theorem actual_countable_birth_or_copy {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : ConditionB μ)
    {ι : Type*} [Countable ι] (d v p : ι→ℝ)
    (ν : ι→ProbabilityMeasure State) (B : ι→BusemannField)
    (hv : ∀ j,v j∈Ioo (0:ℝ) 1) (horder : ∀ j k,d j≤d k→v k≤v j)
    (hν : ∀ j,RecoveringLaw (iidLaw μ) (ν j)) (hrep : ∀ j,Represents μ (p j) (ν j) (B j))
    (hl : ∀ j,BusemannLimit μ (v j) (B j))
    (hlim : ∀ j,DirectionalLimit (ν j) (v j)) :
    ∀ᵐ ω ∂iid μ,∀ j k,d j≤d k→∀ t x : ℤ,
      let h := H (t-1) (actualTiltState (B j) ω)
      let g := H (t-1) (actualTiltState (B k) ω)
      let Z := fun i=>g i-h i
      let Z' := fun i=>H t (actualTiltState (B k) ω) i-H t (actualTiltState (B j) ω) i
      (rowParent h x=rowParent g x ∧ Z' x=Z (rowParent h x)) ∨
        (rowParent h x=x-1 ∧ rowParent g x=x ∧ Z (x-1)<Z' x ∧ Z' x<Z x) := by
  obtain ⟨HP,Hjoint⟩ := actual_countable_tilt_joint d v p ν B hv horder hν hrep hl
  have Hties : ∀ᵐ ω ∂iid μ,∀ j t i,H t (actualTiltState (B j) ω) i≠H t (actualTiltState (B j) ω) (i-1) := by
    rw [ae_all_iff]
    intro j
    exact (HP j).quasiMeasurePreserving.ae (stationary_profile_no_tie (conditionB_no_atom hμ) (hν j) (hv j) (hlim j))
  filter_upwards [Hjoint,Hties] with ω HJ Htie j k hjk t x
  dsimp only
  rw [HJ.1 k t,HJ.1 j t]
  apply birth_or_copy
  · intro i
    have H := HJ.2 j k hjk (t-1) (i-1)
    rw [show i-1+1=i by omega] at H
    exact H
  · exact Htie j (t-1) x
  · exact Htie k (t-1) x

#print axioms actual_countable_birth_or_copy
end KpzJumpAudit
