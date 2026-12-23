module

public import LPP.Tube.Levels
public import LPP.Tube.FactorPiece
import Mathlib.Tactic.Linarith

/-! # The mean of a family of exponential factors, pp. 46–47 -/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace LPP.Tube

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {E : Set Piece} {p q ξ B t M L : ℝ}

/-- The base level is allowed to be negative, so the bound can be made
small uniformly, even with the correction B at every separating step. -/
theorem piece_mean (hξ : 0 < ξ) (ht : t ≤ 0) (hM : ξ * B ≤ M)
    (hL : 0 ≤ L)
    (ht0 : (iid μ).real (above E p q t) ≤ L)
    (ht1 : 2 * Real.exp 4 * (iid μ).real (above E p q t) ≤ L^2)
    (htail : ∀ n : ℕ, (iid μ).real (above E p q (n/ξ)) ≤ 2 * Real.exp (-4*n)) :
    (pieceFactors E p q ξ B hξ.le).mean μ ≤
      ENNReal.ofReal (Real.exp (ξ*(t+B)) + L * momentConstant M) := by
  let z : ℕ → ℝ := fun n => if n = 0 then t else ((n:ℝ)-1)/ξ
  have hz (n : ℕ) : z (n+1) = (n:ℝ)/ξ := by simp [z]
  let A (n : ℕ) := above E p q (z n)
  have hp (n : ℕ) : (iid μ).real (A n) ≤ L * Real.exp (-2*n) := by
    cases n with
    | zero => simpa [A,z] using ht0
    | succ n =>
      simp only [A,hz,Nat.cast_succ]
      apply level_bound measureReal_nonneg hL _ (htail n)
      exact le_trans (mul_le_mul_of_nonneg_left (measureReal_mono
        (above_antitone _ _ _ (ht.trans (by positivity)))) (by positivity)) ht1
  refine exp_levels A (fun n => measurableSet_above ..) hL (Real.exp_pos _).le hp ?_
  intro ω
  rw [peak_pieceFactors]
  refine iSup_le fun a => ?_
  let x := a.val.score ω p q
  by_cases hx : x ≤ t
  · exact le_add_right (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (add_le_add_left hx B) hξ.le)))
  have hs : ∃ n : ℕ, z n < x ∧ ξ*x ≤ (n:ℝ)+1 := by
    by_cases hy : ξ*x ≤ 1
    · exact ⟨0, by simpa [z] using lt_of_not_ge hx, by simpa using hy⟩
    let n := ⌊ξ*x⌋₊
    have hn : n ≠ 0 := ne_of_gt (Nat.floor_pos.mpr (le_of_not_ge hy))
    have he : (n:ℝ) ≤ ξ*x := Nat.floor_le (by linarith)
    refine ⟨n, ?_, (Nat.lt_floor_add_one _).le⟩
    rw [show z n = ((n:ℝ)-1)/ξ from ite_eq_right hn, div_lt_iff₀ hξ]
    linarith
  obtain ⟨n,hn,hu⟩ := hs
  have ha : ω ∈ A n := ⟨a.val,a.property,hn⟩
  refine le_trans ?_ (le_add_left (le_tsum _ n))
  rw [indicator_of_mem ha]
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  rw [mul_add]
  exact add_le_add hu hM

end LPP.Tube
