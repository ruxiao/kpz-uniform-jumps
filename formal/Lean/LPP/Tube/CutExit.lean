module

public import LPP.Tube.CutBasic
import LPP.LowerTail.MarkTerminalVisit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# First exit for a row piece, p. 46

The exit vertex belongs to the completed crossing. A single edge after it
is omitted before restarting at the next vertex.
-/

@[expose] public section
noncomputable section
open Set

namespace LPP.Tube

variable {x u v y t : Site} {m : ℤ} {ν γ D R C₀ : ℝ} {w : ℕ}

/-- Transverse displacement relative to the current center. -/
def offset (ν γ : ℝ) (v : Site) : ℝ := (v.1 : ℝ) - ν * v.2 - γ

theorem offset_step (hν : 0 ≤ ν) (γ : ℝ) (e : Step u v) :
    |offset ν γ v| ≤ |offset ν γ u| + (1 + ν) := by
  have h := abs_le.mp (le_refl |offset ν γ u|)
  apply abs_le.mpr
  rcases e with rfl | rfl <;>
    simp only [offset, east, north, Int.cast_add, Int.cast_one] at h ⊢ <;>
    constructor <;> linarith only [h, hν]

theorem visits_cut (a : Path x u) (e : Step u v) (b : Path v y) :
    (a.append (Path.cons e b)).Visits t ↔ a.Visits t ∨ b.Visits t := by
  simp only [Path.visits_iff_mem_insert, Path.departureSites_append, Path.departureSites,
    Finset.mem_insert, Finset.mem_union]
  tauto

private theorem visits_cons (e : Step x u) (a : Path u y) :
    (Path.cons e a).Visits t ↔ t = x ∨ a.Visits t := by
  simp only [Path.visits_iff_mem_insert, Path.departureSites, Finset.mem_insert]
  tauto

/-- The endpoint is the first vertex to attain distance at least R.
Its overshoot is at most one step. -/
def FirstExit (ν γ R : ℝ) (a : Path x u) : Prop :=
  R ≤ |offset ν γ u| ∧ |offset ν γ u| ≤ R + (1 + ν) ∧
    ∀ t, a.Visits t → t ≠ u → |offset ν γ t| < R

private theorem firstExit_nil (hl : R ≤ |offset ν γ x|)
    (hu : |offset ν γ x| ≤ R + (1 + ν)) : FirstExit ν γ R (Path.nil x) := by
  refine ⟨hl, hu, fun t ht hne => ?_⟩
  simp [Path.visits_iff_mem_insert, Path.departureSites, hne] at ht

/-- Scan the path in order until it reaches the target distance, if it does. -/
theorem first_exit_or_inside (hν : 0 ≤ ν) (a : Path x y)
    (hx : |offset ν γ x| ≤ R + (1 + ν)) :
    (∀ t, a.Visits t → |offset ν γ t| < R) ∨
      ∃ (u : Site) (l : Path x u) (r : Path u y), a = l.append r ∧ FirstExit ν γ R l := by
  induction a with
  | nil x =>
    rcases lt_or_ge |offset ν γ x| R with hs | hs
    · left
      intro t ht
      simp [Path.visits_iff_mem_insert, Path.departureSites] at ht
      exact ht.symm ▸ hs
    exact .inr ⟨x, .nil x, .nil x, rfl, firstExit_nil hs hx⟩
  | @cons x v y e a ih =>
    rcases lt_or_ge |offset ν γ x| R with hs | hs
    · have hv := (offset_step hν γ e).trans (add_le_add_left hs.le _)
      rcases ih hv with h | ⟨u, l, r, rfl, hu, ho, ht⟩
      · left
        intro t ht
        rcases (visits_cons e a).mp ht with rfl | ha
        · exact hs
        exact h _ ha
      · right
        refine ⟨u, Path.cons e l, r, rfl, hu, ho, ?_⟩
        intro t htl hne
        rcases (visits_cons e l).mp htl with rfl | hl
        · exact hs
        exact ht _ hl hne
    exact .inr ⟨x, .nil x, Path.cons e a, rfl, firstExit_nil hs hx⟩

/-- Choose the sign of the exit so the endpoint is close to the new center. -/
theorem FirstExit.exists_sign {a : Path x u} (ha : FirstExit ν γ (D*w) a) :
    ∃ s : Bool, |offset ν (γ + sign s * D * w) u| ≤ 1 + ν := by
  obtain ⟨hl, hu, _⟩ := ha
  rcases le_total 0 (offset ν γ u) with h | h
  · rw [abs_of_nonneg h] at hl hu
    refine ⟨true, abs_le.mpr ?_⟩
    simp only [offset, sign, ↓reduceIte, one_mul] at hl hu ⊢
    constructor <;> linarith only [hl, hu]
  · rw [abs_of_nonpos h] at hl hu
    refine ⟨false, abs_le.mpr ?_⟩
    simp [offset, sign] at hl hu ⊢
    constructor <;> linarith only [hl, hu]

theorem mem_pieces_tube (a : Path x y) (hx : 0 ≤ x.2) (hy : y.2 < 2*m)
    (ht : ∀ t, a.Visits t → |offset ν γ t| ≤ D*w) :
    (⟨x,y,a⟩ : Piece) ∈ pieces (tube m ν γ D w) := by
  intro t hv
  have hd := ht t hv
  obtain ⟨l, r, _⟩ := hv
  exact ⟨hx.trans l.le.2, r.le.2.trans_lt hy, hd⟩

/-- The hypotheses on C₀ and D imply enough room to restart after a crossing. -/
theorem crossing_radius (hC : 2 * (1 + ν) ≤ C₀ * w) (hD : C₀ < D) :
    2 * (1 + ν) ≤ D * w :=
  hC.trans (mul_le_mul_of_nonneg_right hD.le (Nat.cast_nonneg _))

theorem FirstExit.crossing {a : Path x u} (ha : FirstExit ν γ (D*w) a)
    (hν : 0 ≤ ν) (hC : 2 * (1 + ν) ≤ C₀ * w) (hD : C₀ < D)
    (hx : 0 ≤ x.2) (hu : u.2 < 2*m) (hs : |offset ν γ x| ≤ C₀ * w) :
    ∃ s : Bool, (⟨x,u,a⟩ : Piece) ∈ crossings m ν γ D w C₀ (sign s) ∧
      |offset ν (γ + sign s * D * w) u| ≤ 1 + ν := by
  obtain ⟨s, he⟩ := ha.exists_sign
  refine ⟨s, ⟨mem_pieces_tube a hx hu ?_, hs, he.trans (by linarith only [hν, hC])⟩, he⟩
  have hr := crossing_radius hC hD
  intro t ht
  by_cases hu' : t = u
  · subst t
    linarith only [ha.2.1, hr, hν]
  linarith only [ha.2.2 t ht hu', hr, hν]

end LPP.Tube
