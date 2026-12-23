module

public import LPP.Disjoint.PathsComparison

/-!
# Pieces in a deterministic region, p. 45

The event that the maximum exceeds a threshold is expressed by a witness.
This works also for an empty family and for an unbounded region.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set
open LPP.Disjoint

namespace LPP.Tube

/-- A nonempty piece includes both endpoints, even when they coincide. -/
structure Piece where
  start : Site
  finish : Site
  path : Path start finish

instance : Countable Piece := by
  let f : (Σ x : Site, Σ y : Site, Path x y) → Piece := fun s => ⟨s.1, s.2.1, s.2.2⟩
  exact Function.Surjective.countable (f := f) fun a => ⟨⟨a.start, a.finish, a.path⟩, rfl⟩

def Piece.score (a : Piece) (ω : Site → ℝ) (p q : ℝ) : ℝ := a.path.rowScore ω p q

def Piece.test (a : Piece) (p q z : ℝ) : RowTest :=
  ⟨a.start, a.finish, a.path, p, q, z⟩

def Piece.separate (a b : Piece) : Prop :=
  ∀ v, a.path.Visits v → ¬ b.path.Visits v

/-- The region may, in particular, be the vertices of a tube. -/
def pieces (S : Set Site) : Set Piece := {a | ∀ v, a.path.Visits v → v ∈ S}

theorem pieces_finite {S : Set Site} (hS : S.Finite) : (pieces S).Finite := by
  let := hS.to_subtype
  let f : (Σ x : S, Σ y : S, Path x.val y.val) → Piece :=
    fun a => ⟨a.1.val, a.2.1.val, a.2.2⟩
  refine (finite_range f).subset ?_
  intro a ha
  exact ⟨⟨⟨a.start, ha _ a.path.visits_start⟩, ⟨a.finish, ha _ a.path.visits_end⟩, a.path⟩, rfl⟩

/-- Closure under cutting at an edge, omitting the edge from both pieces. -/
def ClosedUnderCut (A : Set Piece) : Prop :=
  ∀ ⦃x u v y : Site⦄ (a : Path x u) (e : Step u v) (b : Path v y),
    (⟨x, y, a.append (Path.cons e b)⟩ : Piece) ∈ A →
      (⟨x, u, a⟩ : Piece) ∈ A ∧ (⟨v, y, b⟩ : Piece) ∈ A

theorem pieces_closedUnderCut (S : Set Site) : ClosedUnderCut (pieces S) := by
  intro x u v y a e b hab
  constructor
  · change ∀ t, a.Visits t → t ∈ S
    rintro t ⟨l, r, rfl⟩
    exact hab t ⟨l, r.append (Path.cons e b), Path.append_assoc ..⟩
  · change ∀ t, b.Visits t → t ∈ S
    rintro t ⟨l, r, rfl⟩
    exact hab t ⟨a.append (Path.cons e l), r, (Path.append_assoc a (Path.cons e l) r).symm⟩

/-- The event of a strict exceedance by some candidate. -/
def above (A : Set Piece) (p q z : ℝ) : Set (Site → ℝ) :=
  {ω | ∃ a ∈ A, z < a.score ω p q}

/-- The event of two strict exceedances with disjoint vertex sets. -/
def twoAbove (A : Set Piece) (p q z : ℝ) : Set (Site → ℝ) :=
  {ω | ∃ a ∈ A, ∃ b ∈ A, a.separate b ∧ z < a.score ω p q ∧ z < b.score ω p q}

theorem above_antitone (A : Set Piece) (p q : ℝ) : Antitone (above A p q) := by
  rintro z t h _ ⟨a, ha, hgt⟩
  exact ⟨a, ha, h.trans_lt hgt⟩

private def tests (A : Set Piece) (p q z : ℝ) : A → RowTest :=
  fun a => a.val.test p q z

private theorem above_eq (A : Set Piece) (p q z : ℝ) :
    above A p q z = (PathFamily.rows (tests A p q z)).event := by
  ext ω
  rw [PathFamily.mem_rows]
  exact ⟨fun ⟨a, ha, hv⟩ => ⟨⟨a, ha⟩, hv⟩, fun ⟨a, hv⟩ => ⟨a.val, a.property, hv⟩⟩

private theorem twoAbove_eq (A : Set Piece) (p q z : ℝ) :
    twoAbove A p q z =
      ((PathFamily.rows (tests A p q z)).pair (PathFamily.rows (tests A p q z))).event := by
  ext ω
  rw [PathFamily.mem_pair_rows]
  exact ⟨fun ⟨a, ha, b, hb, h⟩ => ⟨⟨a, ha⟩, ⟨b, hb⟩, h⟩,
    fun ⟨a, b, h⟩ => ⟨a.val, a.property, b.val, b.property, h⟩⟩

theorem measurableSet_above (A : Set Piece) (p q z : ℝ) : MeasurableSet (above A p q z) := by
  rw [above_eq]
  exact PathFamily.measurable_event _

theorem measurableSet_twoAbove (A : Set Piece) (p q z : ℝ) :
    MeasurableSet (twoAbove A p q z) := by
  rw [twoAbove_eq]
  exact PathFamily.measurable_event _

/-- Lemma 3.4 for the successes of any deterministic subfamily, p. 45. -/
theorem twoAbove_le (μ : Measure ℝ) [IsProbabilityMeasure μ] (A : Set Piece) (p q z : ℝ) :
    (iid μ).real (twoAbove A p q z) ≤ ((iid μ).real (above A p q z)) ^ 2 := by
  rw [twoAbove_eq, above_eq, pow_two]
  exact PathFamily.pair_le μ _ _

end LPP.Tube
