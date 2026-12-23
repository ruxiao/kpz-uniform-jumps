module

public import LPP.LowerTail.Scales
import Mathlib.Tactic.Ring

/-! # Summation over the differences of consecutive interval indices, p. 47 -/

@[expose] public section
noncomputable section
open scoped ENNReal

namespace LPP.Tube

theorem summable_exp_int {δ : ℝ} (hδ : 0 < δ) :
    Summable (fun i : ℤ => Real.exp (δ * (2 - |(i:ℝ)|))) := by
  have h : Summable (fun n : ℕ => Real.exp (δ * (2 - (n : ℝ)))) := by
    have hs := summable_geometric_of_lt_one (Real.exp_pos (-δ)).le
      (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hδ))
    refine (hs.mul_left (Real.exp (2*δ))).congr fun n => ?_
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    ring
  rw [summable_int_iff_summable_nat_and_neg]
  constructor <;> simpa only [Int.cast_neg, abs_neg, Int.cast_natCast, Nat.abs_cast] using h

/-- A uniform cost for summing one interval-index difference. -/
theorem exists_tsum_exp_int {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℝ, 1 ≤ K ∧ (∑' i : ℤ, ENNReal.ofReal (Real.exp (δ * (2 - |(i:ℝ)|)))) ≤
      ENNReal.ofReal K := by
  have h := (summable_exp_int hδ).tsum_ofReal_ne_top
  let S := ∑' i : ℤ, ENNReal.ofReal (Real.exp (δ * (2 - |(i:ℝ)|)))
  exact ⟨max 1 S.toReal, le_max_left _ _,
    (ENNReal.ofReal_toReal h).symm.le.trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))⟩

end LPP.Tube
