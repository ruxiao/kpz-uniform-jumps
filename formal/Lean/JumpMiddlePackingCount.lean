import JumpPackingMeasurableMax
import JumpActualSplitEncoding
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.List.Pairwise

set_option maxHeartbeats 1200000
noncomputable section
open Classical MeasureTheory Set
namespace KpzJumpAudit

variable {Ω J : Type*} [MeasurableSpace Ω]

def activePaths (P : Finset J) (E : J → Set Ω) (ω : Ω) :=
  P.filter (fun p => ω ∈ E p)

/-- Only finitely many membership tests are required.  No measurable
choice of representatives of the middle restrictions is used. -/
theorem measurable_active_stat (P : Finset J) (E : J → Set Ω)
    (hE : ∀ p, MeasurableSet (E p)) (g : Finset J → ℕ) :
    Measurable (fun ω => g (activePaths P E ω)) := by
  have hm (S : Finset J) (hS : S ⊆ P) : MeasurableSet {ω | activePaths P E ω = S} := by
    have he : {ω | activePaths P E ω = S} =
        ⋂ p ∈ P, if p ∈ S then E p else (E p)ᶜ := by
      ext ω
      simp only [mem_ofPred_eq,mem_iInter]
      constructor
      · rintro rfl p hp
        by_cases h : ω ∈ E p <;> simp [activePaths,hp,h]
      · intro h
        ext p
        simp only [activePaths, Finset.mem_filter]
        by_cases hp : p ∈ S
        · have hx := h p (hS hp)
          rw [ite_eq_left hp] at hx
          exact ⟨fun _ => hp, fun _ => ⟨hS hp,hx⟩⟩
        · refine ⟨fun hh => ?_, fun h' => (hp h').elim⟩
          have hx := h p hh.1
          rw [ite_eq_right hp] at hx
          exact (hx hh.2).elim
    rw [he]
    apply Finset.measurableSet_biInter
    intro p _
    split
    · exact hE p
    · exact (hE p).compl
  apply measurable_to_countable'
  intro k
  have he : (fun ω => g (activePaths P E ω)) ⁻¹' {k} =
      ⋃ S ∈ P.powerset.filter (fun S => g S = k), {ω | activePaths P E ω = S} := by
    ext ω
    simp only [mem_preimage,mem_singleton_iff,mem_iUnion,Finset.mem_filter,
      Finset.mem_powerset,mem_ofPred_eq]
    constructor
    · intro h
      exact ⟨_,⟨Finset.filter_subset _ _,h⟩,rfl⟩
    · rintro ⟨S,⟨_,h⟩,he⟩
      rwa [he]
  rw [he]
  exact Finset.measurableSet_biUnion _ fun S h =>
    hm S (Finset.mem_powerset.mp (Finset.mem_filter.mp h).1)

theorem active_packing_bound (P : Finset J) (E : J → Set Ω) (R : J → J → Prop)
    (ω : Ω) (S : Finset J) (hs : S ⊆ activePaths P E ω)
    (hp : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → R p q) :
    S.card ≤ packingMax P E R ω := by
  by_cases h : 0 < S.card
  · exact (packingMax_threshold P E R ω S.card h).2
      ⟨S, (fun _ hj => (Finset.mem_filter.mp (hs hj)).1),le_rfl,
        (fun _ hj => (Finset.mem_filter.mp (hs hj)).2),hp⟩
  · omega

def middleCount (P : Finset (ℕ → ℤ)) (E : (ℕ → ℤ) → Set Ω) (a b : ℕ) (ω : Ω) : ℕ :=
  ((activePaths P E ω).image (fun p => reverseTrace p a b)).card

theorem middleCount_measurable (P : Finset (ℕ → ℤ)) (E : (ℕ → ℤ) → Set Ω)
    (hE : ∀ p, MeasurableSet (E p)) (a b : ℕ) :
    Measurable (middleCount P E a b) :=
  measurable_active_stat P E hE (fun S => (S.image fun p => reverseTrace p a b).card)

/-- A measurable middle count is bounded by the two outer packings
on the same realization, also when there are repeated middle traces. -/
theorem middleCount_le_product (P : Finset (ℕ → ℤ)) (E : (ℕ → ℤ) → Set Ω)
    (a b n : ℕ) (hab : a ≤ b) (hbn : b ≤ n) (ω : Ω)
    (hstep : ∀ p ∈ activePaths P E ω, ∀ t, p t ≤ p (t+1) ∧ p (t+1) ≤ p t + 1)
    (hu : ∀ p ∈ activePaths P E ω, ∀ q ∈ activePaths P E ω,
      ∀ t u, t ≤ a → b ≤ u → u ≤ n → p t = q t → p u = q u →
      ∀ v, a ≤ v → v ≤ b → p v = q v) :
    middleCount P E a b ω ≤ packingMax P E (fun p q => slabDisjoint p q 0 a) ω *
      packingMax P E (fun p q => slabDisjoint p q b n) ω := by
  let A := activePaths P E ω
  let r := fun p => reverseTrace p a b
  have surj : (↑A : Set (ℕ → ℤ)).SurjOn r (↑(A.image r)) := by
    rw [Finset.coe_image]
    exact Set.surjOn_image _ _
  obtain ⟨S,hS,hsinj,himg⟩ := Finset.exists_subset_injOn_image_eq_of_surjOn _ _ surj
  change (A.image r).card ≤ _
  rw [←himg,Finset.card_image_of_injOn hsinj]
  apply two_packing_middle_restrictions S a b n _ _ hab hbn
    (fun p hp => hstep p (hS hp)) (fun p hp q hq => hu p (hS hp) q (hS hq))
  · intro p hp q hq he
    apply hsinj hp hq
    unfold r reverseTrace
    congr 1
    funext i
    exact he _ (by omega) (by omega)
  · intro L hL hLS
    have hn : L.Nodup := hL.imp (fun {p q} h e => by
      subst q
      exact (lt_irrefl _) (h 0 (Nat.zero_le a)))
    have hd : L.Pairwise (fun p q => slabDisjoint p q 0 a) :=
      hL.imp (fun h t _ ht => (h t ht).ne)
    let : Std.Symm (fun p q => slabDisjoint p q 0 a) :=
      ⟨fun _ _ h t ht ht' => (h t ht ht').symm⟩
    rw [← List.toFinset_card_of_nodup hn]
    exact active_packing_bound P E _ ω L.toFinset
      (fun p hp => hS (hLS p (List.mem_toFinset.mp hp)))
      (fun _ hp _ hq hne => hd.forall (List.mem_toFinset.mp hp) (List.mem_toFinset.mp hq) hne)
  · intro F hF hdis
    exact active_packing_bound P E _ ω F (fun _ hp => hS (hF hp)) hdis

#print axioms measurable_active_stat
#print axioms middleCount_measurable
#print axioms middleCount_le_product
end KpzJumpAudit

