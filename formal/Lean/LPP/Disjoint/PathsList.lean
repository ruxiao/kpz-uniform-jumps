module

public import LPP.Disjoint.Paths

/-!
# Simultaneous path tests on disjoint vertex sets, pp. 42–43

A list of families succeeds when one test from each family succeeds and
the selected site sets are pairwise disjoint. Bundling the entire list
as a single family preserves the exact union of the selected site sets.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace LPP.Disjoint

def PathTest.unionSites : List PathTest → Finset Site
  | [] => ∅
  | a :: l => a.sites ∪ unionSites l

theorem PathTest.disjoint_unionSites (S : Finset Site) (l : List PathTest) :
    Disjoint S (PathTest.unionSites l) ↔ ∀ a ∈ l, Disjoint S a.sites := by
  induction l with
  | nil => simp [unionSites]
  | cons a l ih => simp [unionSites, ih]

namespace PathFamily

/-- A list, treated as a single countable family of joint tests. -/
def bundle : List PathFamily → PathFamily
  | [] => ⟨{PathTest.trivial}, countable_singleton _⟩
  | A :: l => A.pair (bundle l)

/-- One successful alternative from each family with pairwise disjoint witnesses. -/
def listEvent (l : List PathFamily) : Set (Site → ℝ) :=
  {ω | ∃ ts : List PathTest,
    List.Forall₂ (fun t A => t ∈ A.tests ∧ ω ∈ t.event) ts l ∧
    ts.Pairwise (fun t u => Disjoint t.sites u.sites)}

private theorem bundle_sites (l : List PathFamily) (ω : Site → ℝ) (S : Finset Site) :
    (∃ t ∈ (bundle l).tests, ω ∈ t.event ∧ t.sites = S) ↔
      ∃ ts : List PathTest, List.Forall₂ (fun t A => t ∈ A.tests ∧ ω ∈ t.event) ts l ∧
        ts.Pairwise (fun t u => Disjoint t.sites u.sites) ∧ PathTest.unionSites ts = S := by
  induction l generalizing S with
  | nil =>
    constructor
    · rintro ⟨t, ht, -, rfl⟩
      have he : t = PathTest.trivial := ht
      exact ⟨[], .nil, .nil, by rw [he]; rfl⟩
    · rintro ⟨ts, hts, -, rfl⟩
      cases hts
      exact ⟨PathTest.trivial, mem_singleton _, mem_univ _, rfl⟩
  | cons A l ih =>
    constructor
    · rintro ⟨_, ⟨a, ha, b, hb, hd, rfl⟩, ⟨hω, hω'⟩, rfl⟩
      obtain ⟨ts, ht, hp, hs⟩ := (ih b.sites).mp ⟨b, hb, hω', rfl⟩
      refine ⟨a :: ts, .cons ⟨ha, hω⟩ ht, List.pairwise_cons.mpr ⟨?_, hp⟩, ?_⟩
      · exact (PathTest.disjoint_unionSites a.sites ts).mp (hs.symm ▸ hd)
      · rw [PathTest.unionSites, hs]
        rfl
    · rintro ⟨ts, ht, hp, rfl⟩
      obtain ⟨a, us, ⟨ha, hω⟩, hu, rfl⟩ := List.forall₂_cons_right_iff.mp ht
      obtain ⟨hd, hp'⟩ := List.pairwise_cons.mp hp
      obtain ⟨b, hb, hω', he⟩ := (ih _).mpr ⟨us, hu, hp', rfl⟩
      have hab : Disjoint a.sites b.sites := by
        rw [he]
        exact (PathTest.disjoint_unionSites ..).mpr hd
      exact ⟨a.combine b, ⟨a, ha, b, hb, hab, rfl⟩, ⟨hω, hω'⟩,
        congrArg (a.sites ∪ ·) he⟩

theorem listEvent_eq (l : List PathFamily) : listEvent l = (bundle l).event := by
  ext ω
  constructor
  · rintro ⟨ts, ht, hp⟩
    obtain ⟨t, hm, he, -⟩ := (bundle_sites l ω _).mpr ⟨ts, ht, hp, rfl⟩
    exact ⟨t, hm, he⟩
  · rintro ⟨t, hm, he⟩
    obtain ⟨ts, ht, hp, -⟩ := (bundle_sites l ω _).mp ⟨t, hm, he, rfl⟩
    exact ⟨ts, ht, hp⟩

theorem measurable_listEvent (l : List PathFamily) : MeasurableSet (listEvent l) := by
  rw [listEvent_eq]
  exact (bundle l).measurable_event

theorem upper_listEvent (l : List PathFamily) : IsUpperSet (listEvent l) := by
  rw [listEvent_eq]
  exact (bundle l).upper_event

theorem listEvent_subset_multiBox (l : List PathFamily) :
    listEvent l ⊆ multiBox (l.map event) := by
  rintro ω ⟨ts, ht, hp⟩
  refine ⟨PathTest.unionSites ts, ?_⟩
  induction ht with
  | nil => exact True.intro
  | @cons a A ts l ha _ ih =>
    obtain ⟨hd, hp'⟩ := List.pairwise_cons.mp hp
    have hw := (a.certifies ω ha.2).mono
      (show a.event ⊆ A.event from fun _ he => ⟨a, ha.1, he⟩)
    exact ⟨a.sites, PathTest.unionSites ts, Finset.subset_union_left,
      Finset.subset_union_right, (PathTest.disjoint_unionSites ..).mpr hd, hw, ih hp'⟩

end PathFamily
end LPP.Disjoint
