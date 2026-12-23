module

public import LPP.Disjoint.Witness
public import LPP.Disjoint.Split
public import LPP.Shape.EntropyPath
public import LPP.Paths.Rows

/-!
# Increasing tests witnessed by path vertices, pp. 42–43

Each test records a finite set of sites certifying the event. Row scores
use both endpoints. A departure sum omits the final vertex. The tests can
be combined by intersection, keeping the union of the two certificates.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace LPP.Disjoint

/-- A measurable increasing event with a specified finite certificate. -/
structure PathTest where
  sites : Finset Site
  event : Set (Site → ℝ)
  upper : IsUpperSet event
  measurable : MeasurableSet event
  certifies : ∀ ω ∈ event, Witness event ω sites

namespace PathTest

variable {x y : Site}

theorem ignores (A : PathTest) {v : Site} (hv : v ∉ A.sites) : Ignores A.event v := by
  intro ω hω η he
  exact A.certifies ω hω η fun z hz => (he z (by rintro rfl; contradiction)).symm

theorem ignores_or (A B : PathTest) (hd : Disjoint A.sites B.sites) (v : Site) :
    Ignores A.event v ∨ Ignores B.event v := by
  by_cases hv : v ∈ A.sites
  · exact Or.inr (B.ignores (Finset.disjoint_left.mp hd hv))
  · exact Or.inl (A.ignores hv)

/-- Strict inequality for a deterministic finite sum of site weights. -/
def sumGT (S : Finset Site) (a : ℝ) : PathTest where
  sites := S
  event := {ω | a < ∑ v ∈ S, ω v}
  upper := fun _ _ h hω => lt_of_lt_of_le hω (Finset.sum_le_sum fun v _ => h v)
  measurable := measurableSet_lt measurable_const
    (S.measurable_sum fun v _ => measurable_pi_apply v)
  certifies := by
    intro ω hω η hη
    exact lt_of_lt_of_eq hω (Finset.sum_congr rfl fun v hv => (hη v hv).symm)

/-- Strict inequality for a departure score. -/
def departureGT (a : Path x y) (b : ℝ) : PathTest := sumGT a.departureSites b

theorem mem_departureGT (a : Path x y) (b : ℝ) (ω : Site → ℝ) :
    ω ∈ (departureGT a b).event ↔ b < a.departure ω := by
  rw [a.departure_eq_sum_sites]
  rfl

/-- The centered row score of a nonempty piece counts both endpoints,
including the single vertex of a zero-step piece. -/
def rowGT (a : Path x y) (p q b : ℝ) : PathTest where
  sites := insert y a.departureSites
  event := {ω | b < a.rowScore ω p q}
  upper := by
    intro ω η h hb
    have hd : a.departure ω ≤ a.departure η := by
      rw [a.departure_eq_sum_sites, a.departure_eq_sum_sites]
      exact Finset.sum_le_sum fun v _ => h v
    exact lt_of_lt_of_le hb (sub_le_sub (sub_le_sub (add_le_add hd (h y)) le_rfl) le_rfl)
  measurable := measurableSet_lt measurable_const
    (((a.measurable_departure.add (measurable_pi_apply _)).sub measurable_const).sub measurable_const)
  certifies := by
    intro ω hω η hη
    have hd : a.departure η = a.departure ω := by
      rw [a.departure_eq_sum_sites, a.departure_eq_sum_sites]
      exact Finset.sum_congr rfl fun v hv => hη v (Finset.mem_insert_of_mem hv)
    change b < a.rowScore η p q
    rw [Path.rowScore, hd, hη y (Finset.mem_insert_self ..)]
    exact hω

@[simp] theorem rowGT_sites (a : Path x y) (p q b : ℝ) :
    (rowGT a p q b).sites = insert y a.departureSites := rfl

@[simp] theorem mem_rowGT (a : Path x y) (p q b : ℝ) (ω : Site → ℝ) :
    ω ∈ (rowGT a p q b).event ↔ b < a.rowScore ω p q := Iff.rfl

def trivial : PathTest where
  sites := ∅
  event := univ
  upper := fun _ _ _ _ => mem_univ _
  measurable := MeasurableSet.univ
  certifies := fun _ _ _ _ => mem_univ _

def combine (A B : PathTest) : PathTest where
  sites := A.sites ∪ B.sites
  event := A.event ∩ B.event
  upper := fun _ _ h hω => ⟨A.upper h hω.1, B.upper h hω.2⟩
  measurable := A.measurable.inter B.measurable
  certifies := fun ω hω η he =>
    ⟨A.certifies ω hω.1 η (fun v hv => he v (Finset.mem_union_left _ hv)),
      B.certifies ω hω.2 η (fun v hv => he v (Finset.mem_union_right _ hv))⟩

end PathTest

/-- Countable alternatives, such as paths of arbitrary displacement. -/
structure PathFamily where
  tests : Set PathTest
  countable : tests.Countable

namespace PathFamily

instance (A : PathFamily) : Countable A.tests := A.countable.to_subtype

def ofIndexed {κ : Type*} [Countable κ] (T : κ → PathTest) : PathFamily :=
  ⟨range T, countable_range _⟩

def event (A : PathFamily) : Set (Site → ℝ) := {ω | ∃ t ∈ A.tests, ω ∈ t.event}

theorem measurable_event (A : PathFamily) : MeasurableSet A.event := by
  have he : A.event = ⋃ t ∈ A.tests, t.event := by ext; simp [event]
  rw [he]
  exact MeasurableSet.biUnion A.countable fun t _ => t.measurable

theorem upper_event (A : PathFamily) : IsUpperSet A.event := by
  rintro ω η h ⟨t, ht, hω⟩
  exact ⟨t, ht, t.upper h hω⟩

@[simp] theorem mem_event_ofIndexed {κ : Type*} [Countable κ] (T : κ → PathTest)
    (ω : Site → ℝ) : ω ∈ (ofIndexed T).event ↔ ∃ k, ω ∈ (T k).event := by
  simp [ofIndexed, event]

/-- The alternative certificates must be disjoint for simultaneous use. -/
def pair (A B : PathFamily) : PathFamily where
  tests := {t | ∃ a ∈ A.tests, ∃ b ∈ B.tests, Disjoint a.sites b.sites ∧ t = a.combine b}
  countable := by
    refine ((A.countable.prod B.countable).image
      (fun z : PathTest × PathTest => z.1.combine z.2)).mono ?_
    rintro _ ⟨a, ha, b, hb, -, rfl⟩
    exact ⟨(a, b), ⟨ha, hb⟩, rfl⟩

theorem mem_pair_event (A B : PathFamily) (ω : Site → ℝ) :
    ω ∈ (A.pair B).event ↔ ∃ a ∈ A.tests, ∃ b ∈ B.tests,
      Disjoint a.sites b.sites ∧ ω ∈ a.event ∧ ω ∈ b.event := by
  constructor
  · rintro ⟨_, ⟨a, ha, b, hb, hd, rfl⟩, hω⟩
    exact ⟨a, ha, b, hb, hd, hω⟩
  · rintro ⟨a, ha, b, hb, hd, hω⟩
    exact ⟨_, ⟨a, ha, b, hb, hd, rfl⟩, hω⟩

theorem pair_subset_box (A B : PathFamily) : (A.pair B).event ⊆ box A.event B.event := by
  intro ω hω
  obtain ⟨a, ha, b, hb, hd, he, hf⟩ := (mem_pair_event A B ω).mp hω
  exact ⟨_, _, hd, (a.certifies ω he).mono (fun _ h => ⟨a, ha, h⟩),
    (b.certifies ω hf).mono (fun _ h => ⟨b, hb, h⟩)⟩

end PathFamily
end LPP.Disjoint
