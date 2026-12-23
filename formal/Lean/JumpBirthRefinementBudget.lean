import JumpUniformIncrementSeparation
import JumpTiltTraceOrder

noncomputable section
open Classical MeasureTheory Set LPP LPP.Shape LPP.Landscape LPP.Directional LPP.Stationary LPP.Profile
namespace KpzJumpAudit.FiniteLPP

/-- Actual surviving-origin birth event under refinement of an ordered
finite tilt mesh: its witness belongs to one refined cell. No claim
that surviving refined births force survival in the original cell. -/
theorem actual_birth_refinement_union (d : ℕ→ℝ) (B : ℕ→BusemannField)
    (hd : Monotone d) (hB : ∀ j,BusemannLimit uniformWeights (uniformContact (d j)) (B j))
    (m k : ℕ) (hm : 0<m) :
    ∀ᵐ ω ∂iid uniformWeights,ω∈actualBirthSurvival (B 0) (B m) k→
      ∃ j<m,ω∈actualBirthSurvival (B j) (B (j+1)) k := by
  have hpair (j l : ℕ) :
      ∀ᵐ ω ∂iid uniformWeights,j≤l→∀ t x : ℤ,
        H t (actualTiltState (B j) ω) x-H t (actualTiltState (B j) ω) (x-1)≤
        H t (actualTiltState (B l) ω) x-H t (actualTiltState (B l) ω) (x-1) := by
    by_cases hj : j≤l
    · filter_upwards [actual_direction_profile_order (uniform_contact_interior (d l)) (uniform_contact_interior (d j))
        (uniform_contact_antitone (hd hj)) (hB l) (hB j)] with ω H _ t x
      have HH := H t (x-1)
      rwa [show x-1+1=x by omega] at HH
    · exact Filter.Eventually.of_forall fun _ H=>False.elim (hj H)
  have horder : ∀ᵐ ω ∂iid uniformWeights,∀ j l,j≤l→∀ t x : ℤ,
        H t (actualTiltState (B j) ω) x-H t (actualTiltState (B j) ω) (x-1)≤
        H t (actualTiltState (B l) ω) x-H t (actualTiltState (B l) ω) (x-1) := by
    rw [ae_all_iff];intro j;rw [ae_all_iff];exact hpair j
  filter_upwards [horder] with ω Ho h
  let F := fun j t=>H t (actualTiltState (B j) ω)
  obtain ⟨x,hcommon,hx,hbirth⟩ := (actualBirthSurvival_trace (B 0) (B m) k ω).mp h
  change (∀ i≤k,backTrace (F 0) i k x=backTrace (F m) i k x) at hcommon
  change backTrace (F 0) k k x=0 at hx
  have hs : backTrace (F 0) (k+1) k x≠backTrace (F m) (k+1) k x := by
    rw [backTrace_succ_last,backTrace_succ_last,hx,←hcommon k le_rfl,hx,sub_self]
    exact hbirth
  obtain ⟨j,⟨hjm,hjc,hjs⟩,_⟩ := surviving_birth_refinement m k hm F Ho k x hcommon hs
  have hJ := backTrace_common_prefix (F 0) (F j) (F m) (Ho 0 j (Nat.zero_le _)) (Ho j m hjm.le) k k x hcommon k le_rfl
  rw [hx] at hJ
  have hK := hjc k le_rfl
  rw [hJ] at hK
  have hb : pairBirth (F j) (F (j+1)) 0 0 := by
    rw [backTrace_succ_last,backTrace_succ_last,hJ,←hK,sub_self] at hjs
    exact hjs
  exact ⟨j,hjm,(actualBirthSurvival_trace (B j) (B (j+1)) k ω).mpr ⟨x,hjc,hJ,hb⟩⟩

#print axioms actual_birth_refinement_union
end KpzJumpAudit.FiniteLPP

namespace KpzJumpAudit.FiniteLPP
open Classical MeasureTheory Set LPP LPP.Shape LPP.Landscape LPP.Directional LPP.Stationary LPP.Profile

theorem actual_birth_refinement_probability (d : ℕ→ℝ) (B : ℕ→BusemannField)
    (hd : Monotone d) (hB : ∀ j,BusemannLimit uniformWeights (uniformContact (d j)) (B j))
    (m k : ℕ) (hm : 0<m) :
    (iid uniformWeights).real (actualBirthSurvival (B 0) (B m) k)≤
      ∑ j∈Finset.range m,(iid uniformWeights).real (actualBirthSurvival (B j) (B (j+1)) k) := by
  let E := fun j=>actualBirthSurvival (B j) (B (j+1)) k
  have H : actualBirthSurvival (B 0) (B m) k ≤ᵐ[iid uniformWeights] ⋃ j∈Finset.range m,E j := by
    filter_upwards [actual_birth_refinement_union d B hd hB m k hm] with ω hw
    intro h
    obtain ⟨j,hj,hE⟩ := hw h
    exact mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨Finset.mem_range.mpr hj,hE⟩⟩
  exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae H)).trans (measureReal_biUnion_finset_le _ _)

#print axioms actual_birth_refinement_probability
end KpzJumpAudit.FiniteLPP
