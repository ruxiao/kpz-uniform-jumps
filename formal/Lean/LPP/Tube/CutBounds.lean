module

public import LPP.Tube.CutList
public import LPP.Tube.Split
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Displacement and additive score bounds after successive exits, p. 46
-/

@[expose] public section
noncomputable section
open Set

namespace LPP.Tube

variable {m : ℤ} {ν γ D C₀ : ℝ} {w : ℕ} {x u v y : Site}
  {a : Path x y} {ss : List Bool} {l : List Piece} {r : Option Piece} {p q B : ℝ}

private theorem step_back (t : Site) (s : Bool) (k : ℕ)
    (h : |offset ν (γ + sign s * D * w) t| ≤ ((k : ℝ) + 3) * D * w)
    (hR : 0 ≤ D * w) :
    |offset ν γ t| ≤ (((k + 1 : ℕ) : ℝ) + 3) * D * w := by
  have hs : |sign s * D * w| = D * w := by
    rw [mul_assoc, abs_mul, abs_sign, one_mul, abs_of_nonneg hR]
  rw [show offset ν γ t = offset ν (γ + sign s * D * w) t + sign s * D * w by
    unfold offset; ring]
  refine (abs_add_le _ _).trans ((add_le_add h hs.le).trans_eq ?_)
  rw [Nat.cast_succ]
  ring

private theorem crossing_displacement {b : Piece} {σ : ℝ}
    (h : b ∈ crossings m ν γ D w C₀ σ) (hR : 0 ≤ D * w) (k : ℕ)
    (t : Site) (ht : b.path.Visits t) :
    |offset ν γ t| ≤ ((k : ℝ) + 3) * D * w := by
  refine (h.1 t ht).2.2.trans ?_
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (Nat.cast_nonneg k)) hR

/-- Every visited vertex is within the deterministic displacement for this
number of exits, including vertices of the remainder. -/
theorem Cuts.displacement (h : Cuts m ν D w C₀ γ a ss l r) (hR : 0 ≤ D * w)
    (t : Site) (ht : a.Visits t) :
    |offset ν γ t| ≤ ((ss.length : ℝ) + 3) * D * w := by
  induction h with
  | stay a _ hi =>
    simp only [List.length_nil, Nat.cast_zero, zero_add]
    linarith only [hi t ht, hR]
  | last _ _ ha _ => exact crossing_displacement ha hR _ t ht
  | more a e b s ha _ _ ih =>
    rcases (visits_cut a e b).mp ht with hl | hr
    · exact crossing_displacement ha hR _ t hl
    exact step_back t s _ (ih hr) hR

/-- Splitting at an edge requires at most the price difference. -/
theorem score_append_cons_le (a : Path x u) (e : Step u v) (b : Path v y)
    (ω : Site → ℝ) (hB : |p - q| ≤ B) :
    (a.append (Path.cons e b)).rowScore ω p q ≤
      (a.rowScore ω p q + B) + b.rowScore ω p q := by
  have hc := rowScore_cut ω p q a e b
  split at hc
  · linarith only [hc, (abs_nonneg _).trans hB]
  · linarith only [hc, (neg_le_abs _).trans hB]

/-- Allow one correction per completed crossing, even when the last crossing
ends the piece. The empty remainder contributes zero. -/
theorem Cuts.score_le (h : Cuts m ν D w C₀ γ a ss l r) (ω : Site → ℝ)
    (hB : |p - q| ≤ B) :
    a.rowScore ω p q ≤ (l.map fun b => b.score ω p q + B).sum +
      (r.toList.map fun b => b.score ω p q).sum := by
  induction h with
  | stay => simp [Piece.score]
  | last =>
    simp only [Piece.score, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Option.toList_none, add_zero]
    exact le_add_of_nonneg_right ((abs_nonneg _).trans hB)
  | more a e b s _ _ _ ih =>
    rw [List.map_cons, List.sum_cons, add_assoc]
    exact (score_append_cons_le a e b ω hB).trans (add_le_add le_rfl ih)

end LPP.Tube
