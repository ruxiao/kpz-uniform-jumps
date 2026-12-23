module

public import LPP.Tube.Geometry
public import LPP.LowerTail.Outer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Outer displacement for a crossing of a wide tube, p. 46

The midpoint of the band differs from the first minimizer by at most half
the width. Rounding both outer columns changes their difference by at most one.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace LPP.Tube
open Shape LowerTail

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p A C D σ : ℝ}
  {m : ℤ} {K : ℕ} {hm : 0 < m}

theorem outerMidpoint_sub_firstMin_half (hμ : ConditionB μ) (hp : (∫ t, t ∂μ) < p)
    (hA : costScale μ p hm ≤ A) :
    |outerMidpoint μ p hm A - firstMin μ p hm| ≤ (widthAt μ p hm A : ℝ) / 2 := by
  have h := firstMin_mem hμ hp hA
  rw [costBand_eq_Ico hμ hp hA, mem_Ico] at h
  have hl : (bandLeft μ p hm A : ℝ) ≤ firstMin μ p hm := by exact_mod_cast h.1
  have hu : (firstMin μ p hm : ℝ) < bandLeft μ p hm A + (widthAt μ p hm A : ℝ) := by
    exact_mod_cast h.2
  rw [outerMidpoint, abs_le]
  constructor <;> linarith only [hl, hu]

theorem outerMidpoint_sub_firstMin (hμ : ConditionB μ) (hp : (∫ t, t ∂μ) < p)
    (hA : costScale μ p hm ≤ A) :
    |outerMidpoint μ p hm A - firstMin μ p hm| ≤ widthAt μ p hm A :=
  (outerMidpoint_sub_firstMin_half hμ hp hA).trans (half_le_self (Nat.cast_nonneg _))

private theorem outer_displacement_aux {a ν j w : ℝ} (γ : ℝ)
    (hw : 1 ≤ w) (ha : |a - m * ν| ≤ w)
    (hj : |j - ((2 * (K : ℝ) + 2) * m) * ν| ≤ C * w)
    (hσ : |σ| = 1) (hD : 2 * (C + 2 * K + 1) ≤ D) :
    D * w / 2 ≤ |((upperOuterColumn (γ + σ * D * w) m ν K a -
      lowerOuterColumn γ K a : ℤ) : ℝ) - j| := by
  have hσ' : σ = 1 ∨ σ = -1 := by
    rcases le_total 0 σ with h | h
    · exact .inl ((abs_of_nonneg h).symm.trans hσ)
    · rw [abs_of_nonpos h] at hσ
      exact .inr (by linarith)
  have hc := mul_le_mul_of_nonneg_right hD (zero_le_one.trans hw)
  obtain ⟨ha₁, ha₂⟩ := abs_le.mp ha
  have h₁ := mul_le_mul_of_nonneg_left ha₁ (Nat.cast_nonneg (α := ℝ) K)
  have h₂ := mul_le_mul_of_nonneg_left ha₂ (Nat.cast_nonneg (α := ℝ) K)
  rw [abs_le] at hj
  rw [Int.cast_sub, upperOuterColumn, lowerOuterColumn]
  rcases hσ' with rfl | rfl
  · refine le_trans ?_ (le_abs_self _)
    linarith only [h₁, hj, hc, hw, Int.floor_le (γ - K * a),
      Int.lt_floor_add_one (γ + 1 * D * w + 2 * m * ν + K * a)]
  · refine le_trans ?_ (neg_le_abs _)
    linarith only [h₂, hj, hc, hw, Int.lt_floor_add_one (γ - K * a),
      Int.floor_le (γ + -1 * D * w + 2 * m * ν + K * a)]

/-- The two deterministic outer columns force a displacement at least
`D * w / 2` from the optimal displacement at the combined height. -/
theorem wide_outer_displacement (hμ : ConditionB μ) (hp : (∫ t, t ∂μ) < p)
    (hA : costScale μ p hm ≤ A) {hM : 0 < (2 * (K : ℤ) + 2) * m}
    (hj : |(firstMin μ p hM : ℝ) - (((2 * (K : ℤ) + 2) * m : ℤ) : ℝ) *
      outerSlope μ p hm| ≤ C * widthAt μ p hm A)
    (hσ : |σ| = 1) (hD : 2 * (C + 2 * K + 1) ≤ D) (γ : ℝ) :
    let w := widthAt μ p hm A
    let a := outerMidpoint μ p hm A
    let ν := outerSlope μ p hm
    D * w / 2 ≤ |((upperOuterColumn (γ + σ * D * w) m ν K a -
      lowerOuterColumn γ K a : ℤ) : ℝ) - firstMin μ p hM| := by
  have hw : 1 ≤ (widthAt μ p hm A : ℝ) := by
    exact_mod_cast (show 1 ≤ widthAt μ p hm A from widthAt_pos hμ hp hA)
  have he : (m : ℝ) * outerSlope μ p hm = firstMin μ p hm := by
    rw [outerSlope, mul_div_cancel₀ _ (Int.cast_pos.mpr hm : 0 < (m : ℝ)).ne']
  push_cast at hj
  exact outer_displacement_aux γ hw (by rw [he]; exact outerMidpoint_sub_firstMin hμ hp hA)
    hj hσ hD

end LPP.Tube
