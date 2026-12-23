module

public import LPP.Tube.StripBasic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Grouping the intermediate columns into intervals, p. 47
-/

@[expose] public section
noncomputable section

namespace LPP.Tube

variable {m l b y i : ℤ} {ν γ δ : ℝ} {w : ℕ}

/-- The index of the interval containing the entrance column. -/
def stripIndex (m : ℤ) (ν γ : ℝ) (w : ℕ) (b : ℤ) : ℤ :=
  ⌊((b : ℝ) - γ - m*ν) / w⌋

theorem stripIndex_mem (m : ℤ) (ν γ : ℝ) (hw : 0 < w) (b : ℤ) :
    |(b : ℝ) - (γ + m*ν + stripIndex m ν γ w b * (w : ℝ))| ≤ w := by
  have hw' : (0 : ℝ) < w := Nat.cast_pos.mpr hw
  have hlo := (le_div_iff₀ hw').mp (Int.floor_le (((b : ℝ) - γ - m*ν) / w))
  have hhi := (div_lt_iff₀ hw').mp (Int.lt_floor_add_one (((b : ℝ) - γ - m*ν) / w))
  rw [abs_le, stripIndex]
  constructor <;> linarith only [hlo, hhi, hw']

/-- The center of interval i is within one width of the entrance. Thus the
entrance deviation pays for all but one unit of the index displacement. -/
theorem stripIndex_distance (hi : |(b : ℝ) - (γ + m*ν + i*(w : ℝ))| ≤ w) :
    |(i : ℝ)| * w ≤ |(b : ℝ) - γ - m*ν| + w := by
  have ht := abs_sub_le ((b : ℝ) - γ - m*ν) 0 ((b : ℝ) - (γ + m*ν + i*(w : ℝ)))
  rw [sub_zero, zero_sub, abs_neg, show (b : ℝ) - γ - m*ν -
      (b - (γ + m*ν + i*(w : ℝ))) = i*(w : ℝ) by ring,
    abs_mul, abs_of_nonneg (Nat.cast_nonneg w : (0 : ℝ) ≤ w)] at ht
  exact ht.trans (add_le_add le_rfl hi)

/-- The doubled initial tilt leaves the summable penalty on the interval index. -/
theorem strip_penalty (l y : ℤ) (hw : 0 < w) (hδ : 0 ≤ δ)
    (hi : |(b : ℝ) - (γ + m*ν + i*(w : ℝ))| ≤ w) :
    δ * |(y : ℝ) - γ - ((m + l : ℤ) : ℝ) * ν| / w ≤
      δ * (2 - |(i : ℝ)|) + 2 * δ * |(b : ℝ) - γ - m*ν| / w +
        δ * |(y : ℝ) - (γ + m*ν + i*(w : ℝ)) - l*ν| / w := by
  have ht := abs_add_le ((y : ℝ) - (γ + m*ν + i*(w : ℝ)) - l*ν) (i*(w : ℝ))
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg w : (0 : ℝ) ≤ w),
    show (y : ℝ) - (γ + m*ν + i*(w : ℝ)) - l*ν + i*(w : ℝ) =
      (y : ℝ) - γ - ((m + l : ℤ) : ℝ) * ν by rw [Int.cast_add]; ring] at ht
  have hs : |(y : ℝ) - γ - ((m+l : ℤ) : ℝ) * ν| ≤
      (2 - |(i : ℝ)|) * w + 2 * |(b : ℝ) - γ - m*ν| +
        |(y : ℝ) - (γ + m*ν + i*(w : ℝ)) - l*ν| := by
    linarith only [ht, stripIndex_distance hi]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs hδ)
    (Nat.cast_nonneg w)).trans_eq ?_
  rw [mul_add, mul_add, add_div, add_div, ← mul_assoc δ (2 - |(i : ℝ)|),
    mul_div_cancel_right₀ _ (Nat.cast_pos.mpr hw).ne']
  ring

end LPP.Tube
