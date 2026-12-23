module

public import Mathlib.Data.Finset.Lattice.Basic
public import Mathlib.Data.Finset.Disjoint
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Logic.Function.DependsOn
public import Mathlib.Order.UpperLower.Basic

/-!
# Disjoint witnesses, pp. 42–43

Proved, deterministic part of Lemma 3.4. Witnesses are finite sets of
coordinates. Certifying an increasing event is itself an increasing
event that depends only on the specified coordinates. A list of events
can use disjoint witnesses inside a given finite set. That set then
certifies disjoint occurrence of the whole list.
-/

@[expose] public section

open Set

namespace LPP.Disjoint

variable {ι α : Type*} {E F G H : Set (ι → α)} {x y : ι → α} {S T U : Finset ι}

/-- Every word agreeing with `x` on `S` belongs to the event. -/
def Witness (E : Set (ι → α)) (x : ι → α) (S : Finset ι) : Prop :=
  ∀ y, (∀ i ∈ S, y i = x i) → y ∈ E

def certified (E : Set (ι → α)) (S : Finset ι) : Set (ι → α) :=
  {x | Witness E x S}

def box (E F : Set (ι → α)) : Set (ι → α) :=
  {x | ∃ S T : Finset ι, Disjoint S T ∧ Witness E x S ∧ Witness F x T}

theorem Witness.mem (h : Witness E x S) : x ∈ E :=
  h x fun _ _ ↦ rfl

theorem Witness.mono (h : Witness E x S) (hEF : E ⊆ F) : Witness F x S :=
  fun z hz ↦ hEF (h z hz)

theorem Witness.superset (h : Witness E x S) (hst : S ⊆ T) : Witness E x T :=
  fun z hz ↦ h z fun i hi ↦ hz i (hst hi)

theorem Witness.congr (h : Witness E x S) (he : ∀ i ∈ S, x i = y i) : Witness E y S :=
  fun z hz ↦ h z fun i hi ↦ (hz i hi).trans (he i hi).symm

theorem Witness.certified (h : Witness E x S) : Witness (certified E S) x S :=
  fun _ he ↦ h.congr fun i hi ↦ (he i hi).symm

theorem Witness.of_dependsOn (h : DependsOn (fun z ↦ z ∈ E) (S : Set ι)) (hx : x ∈ E) :
    Witness E x S :=
  fun _ he ↦ Eq.mpr (h he) hx

theorem certified_subset (E : Set (ι → α)) (S : Finset ι) : certified E S ⊆ E :=
  fun _ hx ↦ Witness.mem hx

theorem mem_certified_iff (he : ∀ i ∈ S, x i = y i) :
    x ∈ certified E S ↔ y ∈ certified E S :=
  ⟨fun h ↦ Witness.congr h he, fun h ↦ Witness.congr h fun i hi ↦ (he i hi).symm⟩

theorem dependsOn_certified (E : Set (ι → α)) (S : Finset ι) :
    DependsOn (fun x ↦ x ∈ certified E S) (S : Set ι) :=
  fun _ _ h ↦ propext (mem_certified_iff h)

@[simp] theorem certified_certified (E : Set (ι → α)) (S : Finset ι) :
    certified (certified E S) S = certified E S :=
  Subset.antisymm (certified_subset _ _) fun _ h ↦ Witness.certified h

theorem certified_eq_of_dependsOn (h : DependsOn (fun z ↦ z ∈ E) (S : Set ι)) :
    certified E S = E :=
  Subset.antisymm (certified_subset _ _) fun _ hx ↦ Witness.of_dependsOn h hx

theorem box_eq_iUnion (E F : Set (ι → α)) :
    box E F = ⋃ S : Finset ι, ⋃ T : Finset ι, ⋃ (_ : Disjoint S T),
      certified E S ∩ certified F T := by
  ext x
  simp only [box, certified, mem_ofPred_eq, mem_iUnion, mem_inter_iff, exists_prop]

theorem box_subset_inter (E F : Set (ι → α)) : box E F ⊆ E ∩ F := by
  rintro x ⟨_, _, -, he, hf⟩
  exact ⟨he.mem, hf.mem⟩

theorem box_comm (E F : Set (ι → α)) : box E F = box F E := by
  ext x
  constructor <;> rintro ⟨S, T, hd, hs, ht⟩ <;> exact ⟨T, S, hd.symm, ht, hs⟩

theorem box_mono (he : E ⊆ G) (hf : F ⊆ H) : box E F ⊆ box G H := by
  rintro x ⟨S, T, hd, hs, ht⟩
  exact ⟨S, T, hd, hs.mono he, ht.mono hf⟩

theorem Witness.box [DecidableEq ι] (he : Witness E x S) (hf : Witness F x T)
    (hd : Disjoint S T) : Witness (box E F) x (S ∪ T) := by
  intro y hy
  exact ⟨S, T, hd, he.congr fun i hi ↦ (hy i (Finset.mem_union_left _ hi)).symm,
    hf.congr fun i hi ↦ (hy i (Finset.mem_union_right _ hi)).symm⟩

section Increasing
variable [Preorder α]

/-- On the witness it suffices to increase every prescribed value. -/
theorem Witness.of_le_on (h : Witness E x S) (hE : IsUpperSet E)
    (hle : ∀ i ∈ S, x i ≤ y i) : y ∈ E := by
  classical
  let z := fun i ↦ if i ∈ S then x i else y i
  have hz : z ∈ E := h z fun i hi ↦ ite_eq_left hi
  refine hE (a := z) ?_ hz
  intro i
  by_cases hi : i ∈ S
  · simpa [z, hi] using hle i hi
  · simp [z, hi]

theorem Witness.mono_word (h : Witness E x S) (hE : IsUpperSet E) (hle : x ≤ y) :
    Witness E y S :=
  fun _ he ↦ h.of_le_on hE fun i hi ↦ (hle i).trans_eq (he i hi).symm

theorem isUpperSet_certified (hE : IsUpperSet E) (S : Finset ι) :
    IsUpperSet (certified E S) :=
  fun _ _ hxy h ↦ Witness.mono_word h hE hxy

theorem isUpperSet_box (hE : IsUpperSet E) (hF : IsUpperSet F) : IsUpperSet (box E F) := by
  rintro x y hxy ⟨S, T, hd, he, hf⟩
  exact ⟨S, T, hd, he.mono_word hE hxy, hf.mono_word hF hxy⟩

end Increasing

/-- Disjoint witnesses for a list using only coordinates in `U`. The
tail may use a subset of the coordinates left after the head. -/
def ListWitness (x : ι → α) : List (Set (ι → α)) → Finset ι → Prop
  | [], _ => True
  | E :: L, U => ∃ S T : Finset ι, S ⊆ U ∧ T ⊆ U ∧ Disjoint S T ∧
      Witness E x S ∧ ListWitness x L T

def multiBox (L : List (Set (ι → α))) : Set (ι → α) :=
  {x | ∃ U : Finset ι, ListWitness x L U}

variable {L : List (Set (ι → α))}

theorem ListWitness.congr (h : ListWitness x L U) (he : ∀ i ∈ U, x i = y i) :
    ListWitness y L U := by
  induction L generalizing U with
  | nil => trivial
  | cons E L ih =>
    obtain ⟨S, T, hs, ht, hd, hw, hl⟩ := h
    exact ⟨S, T, hs, ht, hd, hw.congr fun i hi ↦ he i (hs hi),
      ih hl fun i hi ↦ he i (ht hi)⟩

theorem ListWitness.witness (h : ListWitness x L U) : Witness (multiBox L) x U :=
  fun _ he ↦ ⟨U, h.congr fun i hi ↦ (he i hi).symm⟩

@[simp] theorem multiBox_nil : multiBox ([] : List (Set (ι → α))) = univ :=
  eq_univ_of_forall fun _ ↦ ⟨∅, trivial⟩

theorem mem_multiBox_cons :
    x ∈ multiBox (E :: L) ↔
      ∃ S T : Finset ι, Disjoint S T ∧ Witness E x S ∧ ListWitness x L T := by
  classical
  constructor
  · rintro ⟨_, S, T, -, -, hd, hs, ht⟩
    exact ⟨S, T, hd, hs, ht⟩
  · rintro ⟨S, T, hd, hs, ht⟩
    exact ⟨S ∪ T, S, T, Finset.subset_union_left, Finset.subset_union_right, hd, hs, ht⟩

theorem multiBox_cons_subset_box (E : Set (ι → α)) (L : List (Set (ι → α))) :
    multiBox (E :: L) ⊆ box E (multiBox L) := by
  intro x hx
  obtain ⟨S, T, hd, hs, ht⟩ := mem_multiBox_cons.mp hx
  exact ⟨S, T, hd, hs, ht.witness⟩

@[simp] theorem multiBox_singleton [Fintype ι] (E : Set (ι → α)) :
    multiBox [E] = E := by
  ext x
  rw [mem_multiBox_cons]
  constructor
  · rintro ⟨_, _, -, he, -⟩
    exact he.mem
  · intro hx
    refine ⟨Finset.univ, ∅, disjoint_bot_right, ?_, trivial⟩
    intro y hy
    exact (show y = x from funext fun i ↦ hy i (Finset.mem_univ _)).symm ▸ hx

theorem multiBox_pair (E F : Set (ι → α)) : multiBox [E, F] = box E F := by
  ext x
  rw [mem_multiBox_cons]
  constructor
  · rintro ⟨S, T, hd, hs, U, _, hu, -, -, hw, -⟩
    exact ⟨S, U, hd.mono_right hu, hs, hw⟩
  · rintro ⟨S, T, hd, hs, ht⟩
    exact ⟨S, T, hd, hs, T, ∅, le_rfl, Finset.empty_subset _, disjoint_bot_right, ht, trivial⟩

theorem ListWitness.mono_word [Preorder α] (h : ListWitness x L U)
    (hL : ∀ E ∈ L, IsUpperSet E) (hle : x ≤ y) : ListWitness y L U := by
  induction L generalizing U with
  | nil => trivial
  | cons E L ih =>
    obtain ⟨S, T, hs, ht, hd, hw, hl⟩ := h
    obtain ⟨hE, hL'⟩ := List.forall_mem_cons.mp hL
    exact ⟨S, T, hs, ht, hd, hw.mono_word hE hle, ih hl hL'⟩

theorem isUpperSet_multiBox [Preorder α] (hL : ∀ E ∈ L, IsUpperSet E) :
    IsUpperSet (multiBox L) := by
  rintro x y hxy ⟨U, h⟩
  exact ⟨U, h.mono_word hL hxy⟩

end LPP.Disjoint
