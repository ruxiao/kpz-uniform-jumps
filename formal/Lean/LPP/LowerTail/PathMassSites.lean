module

public import LPP.Paths.Crossing
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image

/-!
# Counting possible sets of initial vertices, p. 40

From any vertex there are at most two choices for the next step. Enumerate
the sets of the first `n` vertices recursively, independently of the eventual
endpoint. This gives a finite family even for paths with a free terminal.
-/

@[expose] public section
open Set

namespace LPP.LowerTail

variable {x y : Site} {S : Finset Site} {n : ℕ}

/-- Candidate sets of the first `n` vertices of paths from `x`. -/
def initialSiteSets : ℕ → Site → Finset (Finset Site)
  | 0, _ => {∅}
  | n + 1, x => (initialSiteSets n (east x) ∪ initialSiteSets n (north x)).image (insert x)

theorem mem_initialSiteSets_succ :
    S ∈ initialSiteSets (n + 1) x ↔
      ∃ y : Site, Step x y ∧ ∃ T ∈ initialSiteSets n y, S = insert x T := by
  rw [initialSiteSets, Finset.mem_image]
  constructor
  · rintro ⟨T, ht, rfl⟩
    rcases Finset.mem_union.mp ht with h | h
    · exact ⟨east x, Or.inl rfl, T, h, rfl⟩
    · exact ⟨north x, Or.inr rfl, T, h, rfl⟩
  · rintro ⟨y, h, T, ht, rfl⟩
    rcases h with rfl | rfl
    · exact ⟨T, Finset.mem_union_left _ ht, rfl⟩
    · exact ⟨T, Finset.mem_union_right _ ht, rfl⟩

theorem card_initialSiteSets_le (n : ℕ) (x : Site) : (initialSiteSets n x).card ≤ 2 ^ n := by
  induction n generalizing x with
  | zero => simp [initialSiteSets]
  | succ n ih =>
    rw [initialSiteSets, pow_succ, Nat.mul_two]
    exact Finset.card_image_le.trans
      ((Finset.card_union_le ..).trans (Nat.add_le_add (ih _) (ih _)))

theorem initialSiteSets_spec (hS : S ∈ initialSiteSets n x) :
    S.card = n ∧ ∀ v ∈ S, layer x ≤ layer v ∧ layer v < layer x + n := by
  induction n generalizing S x with
  | zero =>
    simp only [initialSiteSets, Finset.mem_singleton] at hS
    simp [hS]
  | succ n ih =>
    obtain ⟨y, e, T, ht, rfl⟩ := mem_initialSiteSets_succ.mp hS
    obtain ⟨hc, hl⟩ := ih ht
    have he := e.layer_eq
    have hx : x ∉ T := fun h => by have := (hl x h).1; omega
    refine ⟨by rw [Finset.card_insert_of_notMem hx, hc], ?_⟩
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv
    · omega
    · have := hl v hv
      omega

/-- A path with at least `n` vertices visits every member of one of the
candidate sets. The endpoint counts as a vertex. -/
theorem exists_initialSiteSet (a : Path x y) (hn : n ≤ a.length + 1) :
    ∃ S ∈ initialSiteSets n x, ∀ v ∈ S, a.Visits v := by
  induction n generalizing x with
  | zero => exact ⟨∅, by simp [initialSiteSets], by simp⟩
  | succ n ih =>
    cases a with
    | nil =>
      have hzero : n = 0 := by simp only [Path.length] at hn; omega
      subst n
      refine ⟨{y}, ?_, ?_⟩
      · exact mem_initialSiteSets_succ.mpr
          ⟨east y, Or.inl rfl, ∅, by simp [initialSiteSets], by simp⟩
      · intro v hv
        rw [Finset.mem_singleton.mp hv]
        exact Path.visits_start _
    | @cons x z y e a =>
      obtain ⟨T, ht, ha⟩ := ih a (by rw [Path.length] at hn; omega)
      refine ⟨insert x T, mem_initialSiteSets_succ.mpr ⟨z, e, T, ht, rfl⟩, ?_⟩
      intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hv
      · exact Path.visits_start _
      · exact (ha v hv).cons e

end LPP.LowerTail
