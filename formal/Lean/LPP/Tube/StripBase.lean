module

public import LPP.Tube.StripBasic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# One strip from the estimate for arbitrary pieces, p. 47

The paid endpoint is one row below the entrance vertex. This costs at
most one vertical increment of the transverse penalty.
-/

@[expose] public section
noncomputable section
open scoped ENNReal

namespace LPP.Tube

variable {m : ℤ} {ν γ p q ξ δ : ℝ} {w : ℕ}

private theorem last_vertex_penalty (ν γ : ℝ) (m y : ℤ) (hw : 0 < w) (hδ : 0 ≤ δ) :
    δ * |(y : ℝ) - γ - m*ν| / w ≤
      δ * |ν| + δ * |offset ν γ (y,m-1)| / w := by
  have hw' : 1 ≤ (w : ℝ) := by exact_mod_cast (show 1 ≤ w from hw)
  have he : (y : ℝ) - γ - m*ν = -ν + offset ν γ (y,m-1) := by
    simp only [offset, Int.cast_sub, Int.cast_one]
    ring
  rw [he]
  have ht := abs_add_le (-ν) (offset ν γ (y,m-1))
  rw [abs_neg] at ht
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht hδ)
    (Nat.cast_nonneg _)).trans ?_
  rw [mul_add, add_div]
  exact add_le_add (div_le_self (mul_nonneg hδ (abs_nonneg _)) hw') le_rfl

/-- The one-strip maximum is bounded by the arbitrary-piece maximum. -/
theorem stripPeak_le_cutPeak (hm : 0 < m) (ν γ : ℝ) (hw : 0 < w)
    (p q ξ : ℝ) (hδ : 0 ≤ δ) (ω : Site → ℝ) :
    stripPeak hm ν γ w p q ξ δ ω ≤
      ENNReal.ofReal (Real.exp (δ * |ν|)) * cutPeak m ν γ w w p q ξ δ ω := by
  refine iSup_le fun x => iSup_le fun hx => iSup_le fun y => iSup_le fun hy => ?_
  have h : ((x,0) : Site) ≤ (y,m-1) := ⟨hy, by dsimp; omega⟩
  obtain ⟨a, ha⟩ := exists_optimal_piece ω p q h
  let b : Piece := ⟨(x,0),(y,m-1),a⟩
  have hb : b ∈ initialPieces m ν γ w :=
    ⟨le_rfl, by change m-1 < 2*m; omega, by simpa [b, offset] using hx⟩
  have he : b.score ω p q = endpointValue ω p q hm hy := ha
  have hd : ENNReal.ofReal (Real.exp (ξ * b.score ω p q +
      δ * |offset ν γ (y,m-1)| / w)) ≤ cutPeak m ν γ w w p q ξ δ ω := by
    refine le_iSup_of_le (⟨b, hb⟩ : initialPieces m ν γ w) ?_
    exact le_iSup_of_le (⟨(y,m-1), a.visits_end⟩ : {v // a.Visits v}) le_rfl
  refine le_trans ?_ (mul_le_mul' le_rfl hd)
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, he]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by
    linarith only [last_vertex_penalty ν γ m y hw hδ]))

/-- The doubled tilt used for the lower piece of the recursion. -/
theorem stripPeak_base (hm : 0 < m) (ν γ : ℝ) (hw : 0 < w)
    (p q ξ : ℝ) (hδ : 0 ≤ δ) (ω : Site → ℝ) :
    stripPeak hm ν γ w p q ξ (2*δ) ω ≤
      ENNReal.ofReal (Real.exp (2*δ*|ν|)) * cutPeak m ν γ w w p q ξ (2*δ) ω :=
  stripPeak_le_cutPeak hm ν γ hw p q ξ (by positivity) ω

end LPP.Tube
