import JumpActualTiltState
import JumpUniformStationaryProfile

noncomputable section
open Classical MeasureTheory Set Filter Topology LPP LPP.Shape LPP.Landscape LPP.Directional LPP.Stationary LPP.Profile
namespace KpzJumpAudit.FiniteLPP

structure UniformTilt (C d : ℝ) where
  ν : ProbabilityMeasure State
  B : BusemannField
  law : RecoveringLaw (iidLaw LPP.uniformWeights) ν
  limit : DirectionalLimit ν (uniformContact d)
  rep : Represents LPP.uniformWeights (label LPP.uniformWeights d) ν B
  buse : BusemannLimit LPP.uniformWeights (uniformContact d) B
  moment : MaxBound LPP.uniformWeights (label LPP.uniformWeights d) ν C

def UniformTilt.profile {C d : ℝ} (f : UniformTilt C d) (t : ℤ) (ω : Environment) : Row :=
  H t (actualTiltState f.B ω)

theorem uniform_contact_interior (d : ℝ) : uniformContact d∈Ioo (0:ℝ) 1 :=
  (uniformSlopeIso.symm (OrderDual.toDual d)).property

theorem uniform_contact_antitone : Antitone uniformContact := by
  intro d e h
  exact uniformSlopeIso.symm.monotone (show (OrderDual.toDual e : ℝᵒᵈ)≤OrderDual.toDual d from h)

theorem actual_uniform_tilt_pair {C d e : ℝ} (f : UniformTilt C d) (g : UniformTilt C e) (h : d≤e) :
    ∀ᵐ ω ∂iid LPP.uniformWeights, ∀ t i : ℤ,
      f.profile t ω (i+1)-f.profile t ω i≤g.profile t ω (i+1)-g.profile t ω i := by
  have ho := actual_busemann_order (uniform_contact_interior e) (uniform_contact_interior d)
    (uniform_contact_antitone h) g.buse f.buse
  filter_upwards [ho,actualTiltState_J_eq (uniform_contact_interior d) f.buse,
    actualTiltState_J_eq (uniform_contact_interior e) g.buse] with ω Hord Hf Hg t i
  unfold UniformTilt.profile
  rw [Hf t i,Hg t i]
  apply Hord
  unfold Northwest site
  simp only [Prod.fst_neg,Prod.snd_neg]
  omega

/-- One law per slope, all represented by measurable functions of the
very same iid weights. For a countable slope mesh, the simultaneous
update and spatial increment ordering hold on a single full event. -/
theorem actual_uniform_tilt_family {ι : Type*} [Countable ι] (d : ι→ℝ)
    (a e : ℝ) (hae : a≤e) (hd : ∀ j,d j∈Icc a e) :
    ∃ C : ℝ,0<C ∧ ∃ f : ∀ j,UniformTilt C (d j),
      (∀ j,MeasurePreserving (actualTiltState (f j).B) (iid LPP.uniformWeights) ((f j).ν:Measure State)) ∧
      (∀ᵐ ω ∂iid LPP.uniformWeights,
        (∀ j t,(f j).profile t ω=update (fun i=>ω (-(site i t))) ((f j).profile (t-1) ω)) ∧
        ∀ j k,d j≤d k→∀ t i : ℤ,
          (f j).profile t ω (i+1)-(f j).profile t ω i≤
            (f k).profile t ω (i+1)-(f k).profile t ω i) := by
  obtain ⟨C,hC,H⟩ := uniform_stationary_profile_compact a e hae
  have hf (j : ι) : Nonempty (UniformTilt C (d j)) := by
    obtain ⟨ν,B,hν,hlim,hrep,hb,hm,_,_⟩ := H (d j) (hd j)
    exact ⟨⟨ν,B,hν,hlim,hrep,hb,hm⟩⟩
  let f : ∀ j,UniformTilt C (d j) := fun j=>Classical.choice (hf j)
  refine ⟨C,hC,f,fun j=>actualTiltState_preserving (f j).law (f j).rep,?_⟩
  have hupdate : ∀ᵐ ω ∂iid LPP.uniformWeights,∀ j t,(f j).profile t ω=update
      (fun i=>ω (-(site i t))) ((f j).profile (t-1) ω) := by
    rw [ae_all_iff]
    intro j
    exact actualTiltState_update (f j).law (f j).rep
  have hpair (j k : ι) : ∀ᵐ ω ∂iid LPP.uniformWeights,d j≤d k→∀ t i : ℤ,
      (f j).profile t ω (i+1)-(f j).profile t ω i≤(f k).profile t ω (i+1)-(f k).profile t ω i := by
    by_cases h : d j≤d k
    · exact (actual_uniform_tilt_pair (f j) (f k) h).mono fun _ H _=>H
    · exact Filter.Eventually.of_forall fun _ H=>False.elim (h H)
  have horder : ∀ᵐ ω ∂iid LPP.uniformWeights,∀ j k,d j≤d k→∀ t i : ℤ,
      (f j).profile t ω (i+1)-(f j).profile t ω i≤(f k).profile t ω (i+1)-(f k).profile t ω i := by
    rw [ae_all_iff]
    intro j
    rw [ae_all_iff]
    exact hpair j
  exact hupdate.and horder

#print axioms actual_uniform_tilt_pair
#print axioms actual_uniform_tilt_family
end KpzJumpAudit.FiniteLPP
