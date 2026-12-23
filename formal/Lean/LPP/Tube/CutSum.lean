module

public import LPP.Tube.Cut
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Summation over the signs of the successive exits, p. 47
-/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace LPP.Tube

/-- There are exactly two choices per completed crossing. -/
theorem tsum_signs (f : ℕ → ℝ≥0∞) :
    ∑' ss : List Bool, f ss.length = ∑' k : ℕ, 2 ^ k * f k := by
  rw [← tsum_fiberwise (fun ss : List Bool => f ss.length) List.length]
  refine tsum_congr fun k => ?_
  change (∑' ss : List.Vector Bool k, f ss.val.length) = _
  have he (ss : List.Vector Bool k) : f ss.val.length = f k := congrArg f ss.property
  simp only [he, tsum_fintype, Finset.sum_const, Finset.card_univ, card_vector,
    Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]

/-- Sum the geometric bound with any per-crossing factor. -/
theorem tsum_crossing_weights (c D : ℝ) (r M : ℝ≥0∞) :
    (∑' ss : List Bool, r ^ ss.length * M *
      ENNReal.ofReal (Real.exp (c * ((ss.length : ℝ) + 3) * D))) =
      M * ENNReal.ofReal (Real.exp (c * 3 * D)) *
        (1 - 2 * r * ENNReal.ofReal (Real.exp (c * D)))⁻¹ := by
  rw [tsum_signs (fun k => r ^ k * M * ENNReal.ofReal (Real.exp (c * ((k : ℝ) + 3) * D))),
    ← ENNReal.tsum_geometric, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [show c * ((k : ℝ) + 3) * D = c * 3 * D + k * (c * D) by ring, Real.exp_add,
    ENNReal.ofReal_mul (Real.exp_pos _).le, Real.exp_nat_mul, ENNReal.ofReal_pow
      (Real.exp_pos _).le, mul_pow, mul_pow]
  ac_rfl

private theorem quarter_bound {x : ℝ} (hx : x ≤ 1/4) :
    Real.exp x ≤ 4/3 := by
  refine ((Real.exp_le_exp.mpr hx).trans
    (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num))).trans ?_
  norm_num

/-- With cD at most one quarter, the sum including displacement weights
is at most twelve times the uniform optional remainder bound. -/
theorem tsum_crossing_weights_le {c D : ℝ} (hc : c * D ≤ 1/4) (M : ℝ≥0∞) :
    (∑' ss : List Bool, (1/4 : ℝ≥0∞) ^ ss.length * M *
      ENNReal.ofReal (Real.exp (c * ((ss.length : ℝ) + 3) * D))) ≤ M * 12 := by
  rw [tsum_crossing_weights, mul_assoc]
  apply mul_le_mul_right
  have h₁ : Real.exp (c * 3 * D) ≤ 4 := by
    have h : c * 3 * D ≤ 3/4 := by linarith only [hc]
    refine ((Real.exp_le_exp.mpr h).trans
      (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num))).trans ?_
    norm_num
  have h₂ : 2 * (1/4 : ℝ≥0∞) * ENNReal.ofReal (Real.exp (c*D)) ≤ ENNReal.ofReal (2/3) := by
    have ha := ENNReal.ofReal_le_ofReal
      (show 2 * (1/4) * Real.exp (c*D) ≤ 2/3 by linarith only [quarter_bound hc])
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_div_of_pos (by norm_num)] at ha
    norm_num at ha ⊢
    exact ha
  have h₃ : (1 - ENNReal.ofReal (2/3))⁻¹ = 3 := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num),
      ← ENNReal.ofReal_inv_of_pos (by norm_num), show ((1 : ℝ) - 2/3)⁻¹ = 3 by norm_num]
    norm_num
  refine (mul_le_mul' (ENNReal.ofReal_le_ofReal h₁)
    (ENNReal.inv_le_inv.mpr (tsub_le_tsub_left h₂ _))).trans ?_
  rw [h₃]
  norm_num

end LPP.Tube
