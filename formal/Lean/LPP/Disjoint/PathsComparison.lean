module

public import LPP.Disjoint.PathsProduct
public import LPP.Disjoint.PathsRow

/-!
# Lemma 3.4 for row scores, pp. 42–43

These versions state disjointness directly in terms of visits. Both
endpoints are included. Different entries of the list may have different
countable collections of alternatives and different deterministic thresholds.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace LPP.Disjoint.RowTest

variable (μ : Measure ℝ) [IsProbabilityMeasure μ]

/-- Formula (3.14) for a countable list of pairs of arbitrary countable
families of strict row-score tests. The index of the pair stays the same
in the two independent environments. -/
theorem pair_union_le {κ : Type*} [Countable κ] {ι ρ : κ → Type*}
    [∀ k, Countable (ι k)] [∀ k, Countable (ρ k)]
    (a : ∀ k, ι k → RowTest) (b : ∀ k, ρ k → RowTest) :
    (iid μ).real {ω | ∃ k i j, (a k i).separate (b k j) ∧ (a k i).wins ω ∧ (b k j).wins ω} ≤
      ((iid μ).prod (iid μ)).real
        {z | ∃ k, (∃ i, (a k i).wins z.1) ∧ ∃ j, (b k j).wins z.2} := by
  have h := PathFamily.pair_union_le μ (fun k => PathFamily.rows (a k))
    (fun k => PathFamily.rows (b k))
  simp_rw [PathFamily.mem_pair_rows, PathFamily.mem_rows] at h
  exact h

/-- A countable set of candidate paths with their individual tests. -/
abbrev Family := {s : Set RowTest // s.Countable}

def alternatives (A : Family) : PathFamily :=
  ⟨test '' A.val, A.property.image _⟩

theorem alternatives_event (A : Family) :
    (alternatives A).event = {ω | ∃ a ∈ A.val, a.wins ω} := by
  ext ω
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, hw⟩
    exact ⟨a, ha, hw⟩
  · rintro ⟨a, ha, hw⟩
    exact ⟨_, ⟨a, ha, rfl⟩, hw⟩

/-- A finite list of countable path families, with freely chosen paths
and pairwise disjoint visited vertices. -/
theorem list_le (l : List Family) :
    (iid μ).real {ω | ∃ ts : List RowTest,
        List.Forall₂ (fun t A => t ∈ A.val ∧ t.wins ω) ts l ∧ ts.Pairwise separate} ≤
      (l.map fun A => (iid μ).real {ω | ∃ a ∈ A.val, a.wins ω}).prod := by
  have h := PathFamily.list_le μ (l.map alternatives)
  rw [List.map_map] at h
  simp only [Function.comp_def, alternatives_event] at h
  refine le_trans (measureReal_mono ?_) h
  rintro ω ⟨ts, ht, hd⟩
  refine ⟨ts.map test, ?_, ?_⟩
  · clear hd h
    induction ht with
    | nil => exact .nil
    | @cons a A as As ha _ ih => exact .cons ⟨⟨a, ha.1, rfl⟩, ha.2⟩ ih
  · rw [List.pairwise_map]
    exact hd.imp (fun {a b} he => (a.separate_iff b).mp he)

end LPP.Disjoint.RowTest
