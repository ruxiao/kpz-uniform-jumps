import JumpPackingMoment
import Mathlib.MeasureTheory.Order.Lattice

noncomputable section
open Classical MeasureTheory Set Finset
namespace KpzJumpAudit
variable {Ω : Type*} [MeasurableSpace Ω] {J : Type*}

def packingEvent (E : J→Set Ω) (R : J→J→Prop) (S : Finset J) : Set Ω :=
  {ω | (∀ j∈S,ω∈E j) ∧ (∀ j∈S,∀ k∈S,j ≠ k→R j k)}

/-- The maximum over all actual finite admissible disjoint families.
Its measurability does not require a measurable choice of maximizer. -/
def packingMax (F : Finset J) (E : J→Set Ω) (R : J→J→Prop) (ω : Ω) : ℕ :=
  F.powerset.sup fun S=>if ω∈packingEvent E R S then S.card else 0

theorem packingMax_le (F : Finset J) (E : J→Set Ω) (R : J→J→Prop) (ω : Ω) :
    packingMax F E R ω≤F.card := by
  apply Finset.sup_le
  intro S hS
  split
  · exact Finset.card_le_card (Finset.mem_powerset.mp hS)
  · omega

theorem packingMax_threshold (F : Finset J) (E : J→Set Ω) (R : J→J→Prop)
    (ω : Ω) (k : ℕ) (hk : 0<k) :
    k≤packingMax F E R ω ↔ ∃ S⊆F,k≤S.card ∧ ω∈packingEvent E R S := by
  unfold packingMax
  rw [Finset.le_sup_iff (show ⊥<k from hk)]
  constructor
  · rintro ⟨S,hS,h⟩
    by_cases hE : ω∈packingEvent E R S
    · exact ⟨S,Finset.mem_powerset.mp hS,by simpa only [if_pos hE] using h,hE⟩
    · simp only [if_neg hE] at h
      omega
  · rintro ⟨S,hS,hk',hE⟩
    exact ⟨S,Finset.mem_powerset.mpr hS,by simpa only [if_pos hE] using hk'⟩

theorem packingEvent_measurable (E : J→Set Ω) (hE : ∀ j,MeasurableSet (E j))
    (R : J→J→Prop) (S : Finset J) : MeasurableSet (packingEvent E R S) := by
  by_cases h : ∀ j∈S,∀ k∈S,j ≠ k→R j k
  · have he : packingEvent E R S=⋂ j∈S,E j := by ext ω; simp only [packingEvent,Set.mem_setOf_eq,Set.mem_iInter]; exact ⟨fun H=>H.1,fun H=>⟨H,h⟩⟩
    rw [he]
    exact Finset.measurableSet_biInter S (fun j _=>hE j)
  · have he : packingEvent E R S=∅ := by
      ext ω
      simp only [packingEvent,Set.mem_setOf_eq,Set.mem_empty_iff_false]
      exact ⟨fun H=>h H.2,False.elim⟩
    rw [he]
    exact MeasurableSet.empty

theorem packingMax_measurable (F : Finset J) (E : J→Set Ω)
    (hE : ∀ j,MeasurableSet (E j)) (R : J→J→Prop) :
    Measurable (packingMax F E R) := by
  have H (k : ℕ) : MeasurableSet {ω | k≤packingMax F E R ω} := by
    by_cases hk : 0<k
    · have he : {ω | k≤packingMax F E R ω}=⋃ S∈F.powerset.filter (fun S=>k≤S.card),packingEvent E R S := by
        ext ω
        rw [Set.mem_setOf_eq,packingMax_threshold F E R ω k hk]
        simp only [Set.mem_iUnion,Finset.mem_filter,Finset.mem_powerset]
        constructor
        · rintro ⟨S,hS,hk',h⟩
          exact ⟨S,⟨hS,hk'⟩,h⟩
        · rintro ⟨S,⟨hS,hk'⟩,h⟩
          exact ⟨S,hS,hk',h⟩
      rw [he]
      exact Finset.measurableSet_biUnion _ (fun S _=>packingEvent_measurable E hE R S)
    · have h : k=0 := by omega
      simp [h]
  apply measurable_to_countable'
  intro k
  have he : packingMax F E R ⁻¹' {k}={ω | k≤packingMax F E R ω}\{ω | k+1≤packingMax F E R ω} := by
    ext ω
    simp only [Set.mem_preimage,Set.mem_singleton_iff,Set.mem_diff,Set.mem_setOf_eq]
    omega
  rw [he]
  exact (H k).diff (H (k+1))

#print axioms packingMax_le
#print axioms packingMax_threshold
#print axioms packingMax_measurable
end KpzJumpAudit
