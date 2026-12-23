module

public import LPP.Tube.CutExit
import LPP.Paths.Influence
import Mathlib.Tactic.Linarith

/-!
# Ordered decomposition by successive exits, pp. 46–47

The inductive relation records how the pieces fit together. In particular
each cut consumes exactly one edge between successive pieces, and a final
exit can occur at the very last vertex.
-/

@[expose] public section
noncomputable section
open Set

namespace LPP.Tube

/-- A list of completed first exits followed by a possibly empty remainder. -/
inductive Cuts (m : ℤ) (ν D : ℝ) (w : ℕ) (C₀ : ℝ) :
    ℝ → {x y : Site} → Path x y → List Bool → List Piece → Option Piece → Prop
  | stay {γ : ℝ} {x y : Site} (a : Path x y)
      (ha : (⟨x,y,a⟩ : Piece) ∈ pieces (tube m ν γ D w))
      (hi : ∀ t, a.Visits t → |offset ν γ t| < D * w) :
      Cuts m ν D w C₀ γ a [] [] (some ⟨x,y,a⟩)
  | last {γ : ℝ} {x y : Site} (a : Path x y) (s : Bool)
      (ha : (⟨x,y,a⟩ : Piece) ∈ crossings m ν γ D w C₀ (sign s))
      (he : FirstExit ν γ (D * w) a) :
      Cuts m ν D w C₀ γ a [s] [⟨x,y,a⟩] none
  | more {γ : ℝ} {x u v y : Site} (a : Path x u) (e : Step u v) (b : Path v y)
      (s : Bool) {ss : List Bool} {l : List Piece} {r : Option Piece}
      (ha : (⟨x,u,a⟩ : Piece) ∈ crossings m ν γ D w C₀ (sign s))
      (he : FirstExit ν γ (D * w) a)
      (tail : Cuts m ν D w C₀ (γ + sign s * D * w) b ss l r) :
      Cuts m ν D w C₀ γ (a.append (Path.cons e b)) (s :: ss) (⟨x,u,a⟩ :: l) r

variable {m : ℤ} {ν γ D C₀ : ℝ} {w : ℕ} {x u v y : Site}
  {a : Path x y} {ss : List Bool} {l : List Piece} {r : Option Piece}

private theorem exists_cuts_aux (hν : 0 ≤ ν) (hC : 2 * (1 + ν) ≤ C₀ * w) (hD : C₀ < D)
    (n : ℕ) (a : Path x y) (hn : a.length < n) (hx : 0 ≤ x.2) (hy : y.2 < 2*m)
    (hs : |offset ν γ x| ≤ C₀ * w) :
    ∃ ss l r, Cuts m ν D w C₀ γ a ss l r := by
  induction n generalizing x y γ with
  | zero => omega
  | succ n ih =>
    have hR := mul_le_mul_of_nonneg_right hD.le (Nat.cast_nonneg w : (0 : ℝ) ≤ w)
    have hstart : |offset ν γ x| ≤ D * w + (1 + ν) := by linarith only [hR, hs, hν]
    rcases first_exit_or_inside hν a hstart with hi | ⟨u, c, b, rfl, he⟩
    · exact ⟨_, _, _, .stay a (mem_pieces_tube a hx hy (fun _ hv => (hi _ hv).le)) hi⟩
    obtain ⟨s, hc, hs'⟩ := he.crossing hν hC hD hx (b.le.2.trans_lt hy) hs
    cases b with
    | nil =>
      rw [Path.append_nil]
      exact ⟨_, _, _, .last c s hc he⟩
    | @cons u v y e b =>
      have hn' : b.length < n := by
        have hlen := (c.append (Path.cons e b)).length_eq
        have hlen' := b.length_eq
        have hxv := layer_mono c.le
        have hu := e.layer_eq
        omega
      have hv := (offset_step hν _ e).trans
        (show |offset ν (γ + sign s * D * w) u| + (1 + ν) ≤ C₀ * w by
          linarith only [hs', hC])
      obtain ⟨ss, l, r, ht⟩ := ih b hn' (hx.trans (c.le.2.trans e.le.2)) hy hv
      exact ⟨_, _, _, .more c e b s hc he ht⟩

theorem exists_cuts (hν : 0 ≤ ν) (hC : 2 * (1 + ν) ≤ C₀ * w) (hD : C₀ < D)
    (a : Path x y) (hx : 0 ≤ x.2) (hy : y.2 < 2*m) (hs : |offset ν γ x| ≤ C₀ * w) :
    ∃ ss l r, Cuts m ν D w C₀ γ a ss l r :=
  exists_cuts_aux hν hC hD (a.length + 1) a (Nat.lt_succ_self _) hx hy hs

namespace Cuts

theorem family (h : Cuts m ν D w C₀ γ a ss l r) :
    List.Forall₂ (fun b A => b ∈ A) l (crossingList m ν D w C₀ γ ss) := by
  induction h with
  | stay => exact .nil
  | last _ _ ha _ => exact .cons ha .nil
  | more _ _ _ _ ha _ _ ih => exact .cons ha ih

theorem remainder (h : Cuts m ν D w C₀ γ a ss l r) :
    ∀ b ∈ r, b ∈ pieces (tube m ν (lastCenter D w γ ss) D w) := by
  induction h with
  | stay a ha _ => simpa [lastCenter] using ha
  | last => simp
  | more _ _ _ _ _ _ _ ih => exact ih

theorem start_le (h : Cuts m ν D w C₀ γ a ss l r) :
    ∀ b ∈ l ++ r.toList, x ≤ b.start := by
  induction h with
  | stay => simp
  | last => simp
  | more a e _ _ _ _ _ ih =>
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact le_rfl
    exact a.le.trans (e.le.trans (ih b hb))

theorem pairwise (h : Cuts m ν D w C₀ γ a ss l r) :
    (l ++ r.toList).Pairwise Piece.separate := by
  induction h with
  | stay => simp
  | last => simp
  | more a e _ _ _ _ ht ih =>
    apply List.pairwise_cons.mpr
    refine ⟨?_, ih⟩
    rintro b hb t ⟨_, d, _⟩ ⟨c, _, _⟩
    exact e.lt.not_ge ((ht.start_le b hb).trans (c.le.trans d.le))

end Cuts
end LPP.Tube
