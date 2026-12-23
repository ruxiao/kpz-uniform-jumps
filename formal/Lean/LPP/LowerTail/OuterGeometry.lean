module

public import LPP.LowerTail.OuterBand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rounding the columns of the two outer connections, p. 44

The upper endpoint is specified on row s−1 and the next connection starts
on row s. The extra unit of time costs at most the absolute slope.
-/

@[expose] public section
noncomputable section

namespace LPP.LowerTail

variable {l w K d : ℕ} {m r s x y : ℤ} {γ ν C₀ C B : ℝ}

def lowerOuterColumn (γ : ℝ) (K : ℕ) (a : ℝ) : ℤ := ⌊γ - K * a⌋

def upperOuterColumn (γ : ℝ) (m : ℤ) (ν : ℝ) (K : ℕ) (a : ℝ) : ℤ :=
  ⌊γ + 2 * m * ν + K * a⌋

private theorem outer_integer_split {u : ℤ}
    (hu : |(u : ℝ) - d - K * ((l : ℝ) + (w : ℝ) / 2)| ≤ K * (w : ℝ) / 2) :
    ∃ j : ℕ, u = (j : ℤ) + d ∧ K * l ≤ j ∧ j ≤ K * (l + w) := by
  rw [abs_le] at hu
  have hl : ((K * l : ℕ) : ℤ) ≤ u - d := by
    exact_mod_cast (show (K : ℝ) * l ≤ (u : ℝ) - d by linarith only [hu])
  have hh : u - d ≤ ((K * (l + w) : ℕ) : ℤ) := by
    exact_mod_cast (show (u : ℝ) - d ≤ K * ((l : ℝ) + w) by linarith only [hu])
  obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le ((Int.natCast_nonneg _).trans hl)
  rw [hj] at hl hh
  exact ⟨j, by omega, by exact_mod_cast hl, by exact_mod_cast hh⟩

theorem lowerOuterColumn_split (hw : 0 < w) (hν : |ν| ≤ B)
    (hK : 2 * (C₀ + C + B + 1) ≤ (K : ℝ))
    (hx : |(x : ℝ) - ν * r - γ| ≤ C₀ * w)
    (hd : |(d : ℝ) - ν * r| ≤ C * w) (l : ℕ) :
    ∃ j : ℕ, x - lowerOuterColumn γ K ((l : ℝ) + (w : ℝ) / 2) = (j : ℤ) + d ∧
      K * l ≤ j ∧ j ≤ K * (l + w) := by
  have hw' : 1 ≤ (w : ℝ) := by exact_mod_cast (show 1 ≤ w from hw)
  have hwide := mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg (α := ℝ) w)
  have hB := mul_nonneg ((abs_nonneg _).trans hν) (Nat.cast_nonneg (α := ℝ) w)
  let z := γ - K * ((l : ℝ) + (w : ℝ) / 2)
  have hl := Int.floor_le z
  have hh := Int.lt_floor_add_one z
  apply outer_integer_split
  rw [abs_le] at hx hd
  rw [Int.cast_sub, lowerOuterColumn, abs_le]
  dsimp only [z] at hl hh
  constructor <;> linarith only [hx, hd, hwide, hw', hB, hl, hh]

theorem upperOuterColumn_split (hw : 0 < w) (hν : |ν| ≤ B)
    (hK : 2 * (C₀ + C + B + 1) ≤ (K : ℝ))
    (hy : |(y : ℝ) - ν * ((s - 1 : ℤ) : ℝ) - γ| ≤ C₀ * w)
    (hd : |(d : ℝ) - ν * ((2 * m - s : ℤ) : ℝ)| ≤ C * w) (l : ℕ) :
    ∃ j : ℕ, upperOuterColumn γ m ν K ((l : ℝ) + (w : ℝ) / 2) - y = (j : ℤ) + d ∧
      K * l ≤ j ∧ j ≤ K * (l + w) := by
  have hw' : 1 ≤ (w : ℝ) := by exact_mod_cast (show 1 ≤ w from hw)
  have hwide := mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg (α := ℝ) w)
  have hB := le_mul_of_one_le_right ((abs_nonneg _).trans hν) hw'
  let z := γ + 2 * m * ν + K * ((l : ℝ) + (w : ℝ) / 2)
  have hl := Int.floor_le z
  have hh := Int.lt_floor_add_one z
  apply outer_integer_split
  simp only [abs_le, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_one] at hν hy hd
  rw [Int.cast_sub, upperOuterColumn, abs_le]
  dsimp only [z] at hl hh
  constructor <;> linarith only [hy, hd, hν, hwide, hw', hB, hl, hh]

/-- The required number of slabs may be fixed before choosing the height,
with the total number of slabs a power of two. -/
theorem exists_outer_slab_count (C₀ C B : ℝ) :
    ∃ K n : ℕ, 0 < K ∧ 2 * (C₀ + C + B + 1) ≤ (K : ℝ) ∧
      (2 * (K : ℤ) + 2) = 2 ^ n := by
  obtain ⟨j, hj⟩ := exists_nat_gt (2 * (C₀ + C + B + 1))
  have hpow : j + 1 < 2 ^ (j + 1) := Nat.lt_two_pow_self
  refine ⟨2 ^ (j + 1) - 1, j + 2, by omega, hj.le.trans (Nat.cast_le.mpr (by omega)), ?_⟩
  rw [Nat.cast_sub (by omega : 1 ≤ (2 : ℕ) ^ (j + 1)), Nat.cast_pow,
    Nat.cast_ofNat, Nat.cast_one]
  ring

end LPP.LowerTail

