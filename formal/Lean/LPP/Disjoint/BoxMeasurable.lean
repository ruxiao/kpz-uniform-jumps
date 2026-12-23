module

public import LPP.Disjoint.Witness
public import LPP.Disjoint.Split

/-!
# Cylinder events for the BK inequality, pp. 42–43

Proved for countable sites and countable alphabets with measurable
singletons. Membership in a certificate only depends on the indicated
finite coordinates. Thus each disjoint occurrence is measurable even
if the original events are arbitrary subsets of the infinite product.
For an increasing measurable event over an ordered alphabet with a least
element we can instead test the extension by the least element.
-/

@[expose] public section
open MeasureTheory Set

namespace LPP.Disjoint

variable {ι α κ : Type*} {E F : Set (ι → α)} {S T : Finset ι} {i : ι}

theorem certified_ignores (E : Set (ι → α)) (hi : i ∉ S) : Ignores (certified E S) i := by
  intro x hx y he
  exact Witness.congr hx fun j hj ↦ he j (by rintro rfl; exact hi hj)

theorem certified_ignores_or (E F : Set (ι → α)) (hd : Disjoint S T) (i : ι) :
    Ignores (certified E S) i ∨ Ignores (certified F T) i := by
  by_cases hi : i ∈ S
  · exact Or.inr (certified_ignores _ (Finset.disjoint_left.mp hd hi))
  · exact Or.inl (certified_ignores _ hi)

/-- The index includes the two disjoint sets of prescribed coordinates. -/
abbrev WitnessIndex (ι κ : Type*) :=
  {a : κ × Finset ι × Finset ι // Disjoint a.2.1 a.2.2}

theorem union_box_eq_certified (E F : κ → Set (ι → α)) :
    {x | ∃ k, x ∈ box (E k) (F k)} =
      {x | ∃ a : WitnessIndex ι κ,
        x ∈ certified (E a.val.1) a.val.2.1 ∧ x ∈ certified (F a.val.1) a.val.2.2} := by
  ext x
  constructor
  · rintro ⟨k, S, T, hd, hs, ht⟩
    exact ⟨⟨(k, S, T), hd⟩, hs, ht⟩
  · rintro ⟨⟨⟨k, S, T⟩, hd⟩, hs, ht⟩
    exact ⟨k, S, T, hd, hs, ht⟩

variable [MeasurableSpace α]

theorem measurableSet_certified_of_bot [Preorder α] [OrderBot α] (hE : IsUpperSet E)
    (h : MeasurableSet E) (S : Finset ι) : MeasurableSet (certified E S) := by
  classical
  let f (x : ι → α) (i : ι) := if i ∈ S then x i else ⊥
  have hf : Measurable f := by
    apply Measurable.of_eval
    intro i
    by_cases hi : i ∈ S
    · simpa only [f, ite_eq_left hi] using (measurable_pi_apply i (X := fun _ : ι ↦ α))
    · simp only [f, ite_eq_right hi]
      exact measurable_const
  have he : certified E S = f ⁻¹' E := by
    ext x
    constructor
    · intro hx
      exact hx (f x) fun i hi ↦ ite_eq_left hi
    · intro hx y hy
      refine hE (a := f x) ?_ hx
      intro i
      by_cases hi : i ∈ S
      · simp [f, hi, hy i hi]
      · simp [f, hi]
  rw [he]
  exact h.preimage hf

theorem measurableSet_box_of_certified [Countable ι]
    (hE : ∀ S, MeasurableSet (certified E S)) (hF : ∀ T, MeasurableSet (certified F T)) :
    MeasurableSet (box E F) := by
  rw [box_eq_iUnion]
  exact MeasurableSet.iUnion fun S ↦ MeasurableSet.iUnion fun T ↦
    MeasurableSet.iUnion fun _ ↦ (hE S).inter (hF T)

theorem measurableSet_listWitness [Countable ι] {L : List (Set (ι → α))}
    (hL : ∀ E ∈ L, ∀ S, MeasurableSet (certified E S)) (U : Finset ι) :
    MeasurableSet {x | ListWitness x L U} := by
  induction L generalizing U with
  | nil => simp [ListWitness]
  | cons E L ih =>
    obtain ⟨hE, hL'⟩ := List.forall_mem_cons.mp hL
    simp only [ListWitness, ofPred_exists]
    refine MeasurableSet.iUnion fun S ↦ MeasurableSet.iUnion fun T ↦ ?_
    by_cases h : S ⊆ U ∧ T ⊆ U ∧ Disjoint S T
    · simp only [h.1, h.2.1, h.2.2, true_and]
      exact (hE S).inter (ih hL' T)
    · have he : {x | S ⊆ U ∧ T ⊆ U ∧ Disjoint S T ∧ Witness E x S ∧ ListWitness x L T} = ∅ :=
        eq_empty_of_forall_notMem fun _ hx ↦ h ⟨hx.1, hx.2.1, hx.2.2.1⟩
      rw [he]
      exact MeasurableSet.empty

theorem measurableSet_multiBox_of_certified [Countable ι] {L : List (Set (ι → α))}
    (hL : ∀ E ∈ L, ∀ S, MeasurableSet (certified E S)) :
    MeasurableSet (multiBox L) := by
  rw [multiBox, ofPred_exists]
  exact MeasurableSet.iUnion (measurableSet_listWitness hL)

section CountableAlphabet

variable [Countable α] [MeasurableSingletonClass α]

theorem measurableSet_of_finite_dependence (h : DependsOn (fun x ↦ x ∈ E) (S : Set ι)) :
    MeasurableSet E := by
  let f (x : ι → α) := fun i : S ↦ x i.val
  have hf : Measurable f := Measurable.of_eval fun i ↦ measurable_pi_apply i.val
  have he : E = f ⁻¹' (f '' E) := by
    refine Subset.antisymm (subset_preimage_image _ _) ?_
    rintro x ⟨y, hy, he⟩
    exact Eq.mp (h (fun i hi ↦ congrFun he ⟨i, hi⟩)) hy
  rw [he]
  exact (Set.to_countable (f '' E)).measurableSet.preimage hf

theorem measurableSet_certified (E : Set (ι → α)) (S : Finset ι) :
    MeasurableSet (certified E S) :=
  measurableSet_of_finite_dependence (dependsOn_certified E S)

variable [Countable ι]

theorem measurableSet_box (E F : Set (ι → α)) : MeasurableSet (box E F) := by
  exact measurableSet_box_of_certified (measurableSet_certified E) (measurableSet_certified F)

theorem measurableSet_multiBox (L : List (Set (ι → α))) : MeasurableSet (multiBox L) := by
  exact measurableSet_multiBox_of_certified fun E _ ↦ measurableSet_certified E

end CountableAlphabet
end LPP.Disjoint
