module

public import LPP.Disjoint.BoxMeasurable
public import LPP.Disjoint.Product

/-!
# The BK bounds for pairs and lists, Lemma 3.4

Proved, pp. 42–43. Expand the disjoint event into a countable union
indexed by the pair and both witnesses. The two cylinder events for
each term ignore complementary sets of coordinates, so the product
comparison applies. For a list, the witnesses of the tail certify its
disjoint occurrence and induction gives the product bound.

The discrete version covers arbitrary bit biases, countable ordered
alphabets and countably many sites. The ordered version also covers
measurable increasing events when there is a least letter.
-/

@[expose] public section
open MeasureTheory Set

namespace LPP.Disjoint

variable {ι α κ : Type*} [Countable ι] [LinearOrder α] [MeasurableSpace α]
    [Countable κ] (μ : ι → Measure α) [∀ i, IsProbabilityMeasure (μ i)]

/-- A version of (3.14) requiring only measurability of the certificates. -/
theorem box_union_le_of_certified {E F : κ → Set (ι → α)}
    (he : ∀ k, IsUpperSet (E k)) (hf : ∀ k, IsUpperSet (F k))
    (hme : ∀ k S, MeasurableSet (certified (E k) S))
    (hmf : ∀ k T, MeasurableSet (certified (F k) T)) :
    (Measure.infinitePi μ).real {x | ∃ k, x ∈ box (E k) (F k)} ≤
      ((Measure.infinitePi μ).prod (Measure.infinitePi μ)).real
        {z | ∃ k, z.1 ∈ E k ∧ z.2 ∈ F k} := by
  classical
  let A (a : WitnessIndex ι κ) := certified (E a.val.1) a.val.2.1
  let B (a : WitnessIndex ι κ) := certified (F a.val.1) a.val.2.2
  have hi (a : WitnessIndex ι κ) (i : ι) : Ignores (A a) i ∨ Ignores (B a) i :=
    certified_ignores_or _ _ a.property i
  have hs (a : WitnessIndex ι κ) :
      ∃ T : Finset ι, ∀ x ∈ B a, ∀ y, (∀ i ∈ T, y i = x i) → y ∈ B a :=
    ⟨a.val.2.2, fun _ h ↦ Witness.certified h⟩
  rw [union_box_eq_certified]
  refine (term_union_le μ (E := A) (F := B)
    (fun a ↦ isUpperSet_certified (he _) _) (fun a ↦ isUpperSet_certified (hf _) _)
    (fun _ ↦ hme _ _) (fun _ ↦ hmf _ _) hi hs).trans (measureReal_mono ?_)
  rintro z ⟨a, ha, hb⟩
  exact ⟨a.val.1, certified_subset _ _ ha, certified_subset _ _ hb⟩

theorem box_le_prod_of_certified {E F : Set (ι → α)} (he : IsUpperSet E) (hf : IsUpperSet F)
    (hme : ∀ S, MeasurableSet (certified E S)) (hmf : ∀ T, MeasurableSet (certified F T)) :
    (Measure.infinitePi μ).real (box E F) ≤
      (Measure.infinitePi μ).real E * (Measure.infinitePi μ).real F := by
  rw [← measureReal_prod_prod]
  have h := box_union_le_of_certified μ (E := fun _ : Unit ↦ E)
    (F := fun _ ↦ F) (fun _ ↦ he) (fun _ ↦ hf) (fun _ ↦ hme) (fun _ ↦ hmf)
  refine (measureReal_mono ?_).trans (h.trans (measureReal_mono ?_))
  · exact fun _ hx ↦ ⟨(), hx⟩
  · rintro _ ⟨_, hx, hy⟩
    exact ⟨hx, hy⟩

section CountableAlphabet

variable [Countable α] [MeasurableSingletonClass α]

/-- Lemma 3.4, (3.14), for countably many pairs of increasing events. -/
theorem box_union_le {E F : κ → Set (ι → α)}
    (he : ∀ k, IsUpperSet (E k)) (hf : ∀ k, IsUpperSet (F k)) :
    (Measure.infinitePi μ).real {x | ∃ k, x ∈ box (E k) (F k)} ≤
      ((Measure.infinitePi μ).prod (Measure.infinitePi μ)).real
        {z | ∃ k, z.1 ∈ E k ∧ z.2 ∈ F k} :=
  box_union_le_of_certified μ he hf (fun _ ↦ measurableSet_certified _)
    (fun _ ↦ measurableSet_certified _)

/-- The usual two-event BK inequality. -/
theorem box_le_prod {E F : Set (ι → α)} (he : IsUpperSet E) (hf : IsUpperSet F) :
    (Measure.infinitePi μ).real (box E F) ≤
      (Measure.infinitePi μ).real E * (Measure.infinitePi μ).real F :=
  box_le_prod_of_certified μ he hf (measurableSet_certified _) (measurableSet_certified _)

/-- A list of increasing events, including repeated events and the empty list. -/
theorem multiBox_le_prod {L : List (Set (ι → α))} (hL : ∀ E ∈ L, IsUpperSet E) :
    (Measure.infinitePi μ).real (multiBox L) ≤ (L.map (Measure.infinitePi μ).real).prod := by
  induction L with
  | nil => simp
  | cons E L ih =>
    obtain ⟨he, hl⟩ := List.forall_mem_cons.mp hL
    rw [List.map_cons, List.prod_cons]
    exact (measureReal_mono (multiBox_cons_subset_box _ _)).trans
      ((box_le_prod μ he (isUpperSet_multiBox hl)).trans
        (mul_le_mul_of_nonneg_left (ih hl) measureReal_nonneg))

/-- A finite list of pairs as on p. 42. -/
theorem box_pair_list_le (L : List (Set (ι → α) × Set (ι → α)))
    (hL : ∀ a ∈ L, IsUpperSet a.1 ∧ IsUpperSet a.2) :
    (Measure.infinitePi μ).real {x | ∃ a ∈ L, x ∈ box a.1 a.2} ≤
      ((Measure.infinitePi μ).prod (Measure.infinitePi μ)).real
        {z | ∃ a ∈ L, z.1 ∈ a.1 ∧ z.2 ∈ a.2} := by
  let E := fun i : Fin L.length ↦ (L.get i).1
  let F := fun i : Fin L.length ↦ (L.get i).2
  have h := box_union_le μ (E := E) (F := F) (fun i ↦ (hL _ (List.get_mem L i)).1)
    (fun i ↦ (hL _ (List.get_mem L i)).2)
  refine (measureReal_mono ?_).trans (h.trans (measureReal_mono ?_))
  · rintro x ⟨a, ha, hx⟩
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp ha
    exact ⟨i, hx⟩
  · rintro z ⟨i, he, hf⟩
    exact ⟨L.get i, List.get_mem L i, he, hf⟩

end CountableAlphabet

section LeastLetter

variable [OrderBot α]

theorem box_union_le_of_bot {E F : κ → Set (ι → α)}
    (he : ∀ k, IsUpperSet (E k)) (hf : ∀ k, IsUpperSet (F k))
    (hme : ∀ k, MeasurableSet (E k)) (hmf : ∀ k, MeasurableSet (F k)) :
    (Measure.infinitePi μ).real {x | ∃ k, x ∈ box (E k) (F k)} ≤
      ((Measure.infinitePi μ).prod (Measure.infinitePi μ)).real
        {z | ∃ k, z.1 ∈ E k ∧ z.2 ∈ F k} :=
  box_union_le_of_certified μ he hf
    (fun k ↦ measurableSet_certified_of_bot (he k) (hme k))
    (fun k ↦ measurableSet_certified_of_bot (hf k) (hmf k))

theorem box_le_prod_of_bot {E F : Set (ι → α)} (he : IsUpperSet E) (hf : IsUpperSet F)
    (hme : MeasurableSet E) (hmf : MeasurableSet F) :
    (Measure.infinitePi μ).real (box E F) ≤
      (Measure.infinitePi μ).real E * (Measure.infinitePi μ).real F :=
  box_le_prod_of_certified μ he hf (measurableSet_certified_of_bot he hme)
    (measurableSet_certified_of_bot hf hmf)

theorem multiBox_le_prod_of_bot {L : List (Set (ι → α))} (hL : ∀ E ∈ L, IsUpperSet E)
    (hm : ∀ E ∈ L, MeasurableSet E) :
    (Measure.infinitePi μ).real (multiBox L) ≤ (L.map (Measure.infinitePi μ).real).prod := by
  induction L with
  | nil => simp
  | cons E L ih =>
    obtain ⟨he, hl⟩ := List.forall_mem_cons.mp hL
    obtain ⟨hme, hml⟩ := List.forall_mem_cons.mp hm
    have hmb := measurableSet_multiBox_of_certified
      (fun A ha ↦ measurableSet_certified_of_bot (hl A ha) (hml A ha))
    rw [List.map_cons, List.prod_cons]
    exact (measureReal_mono (multiBox_cons_subset_box _ _)).trans
      ((box_le_prod_of_bot μ he (isUpperSet_multiBox hl) hme hmb).trans
        (mul_le_mul_of_nonneg_left (ih hl hml) measureReal_nonneg))

end LeastLetter
end LPP.Disjoint
