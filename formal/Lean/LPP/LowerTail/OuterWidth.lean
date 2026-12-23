module

public import LPP.LowerTail.OuterBand
public import LPP.LowerTail.Double
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Comparing the width at the original and outer heights, p. 44

At each doubling use four times the previous tolerance. Concatenating
two equal displacements embeds the old band in the new band. The upper
bound follows by iterating (3.11).
-/

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace LPP.LowerTail

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p A : ℝ} {m M : ℤ}
  (hμ : ConditionB μ) (hp : (∫ t, t ∂μ) < p)

include hμ hp

private theorem dyadic_bands {hm : 0 < m} (hA : costScale μ p hm ≤ A) (n : ℕ) :
    ∀ {M : ℤ} (hM : 0 < M), M = 2 ^ n * m →
      costScale μ p hM ≤ 4 ^ n * A ∧
      (widthAt μ p hM (4 ^ n * A) : ℝ) ≤ 64000004 ^ n * widthAt μ p hm A ∧
      ∀ j ∈ costBand μ p hm A, 2 ^ n * j ∈ costBand μ p hM (4 ^ n * A) := by
  induction n with
  | zero =>
    intro M hM he
    simp only [pow_zero, one_mul] at he
    subst M
    simp [hA]
  | succ n ih =>
    intro M hM he
    let N := (2 : ℤ) ^ n * m
    have hN : 0 < N := by unfold N; positivity
    obtain ⟨hc, hw, hi⟩ := ih hN rfl
    have he' : M = N + N := by rw [he, pow_succ]; unfold N; ring
    clear he
    subst M
    rw [show (4 : ℝ) ^ (n + 1) * A = 4 * (4 ^ n * A) by ring]
    have hc' := (costScale_double hμ hp hN).trans (mul_le_mul_of_nonneg_left hc
      (by norm_num : (0 : ℝ) ≤ 4))
    refine ⟨hc', ?_, ?_⟩
    · have hu := widthAt_double hμ hp hc hc' (by norm_num : (1 : ℝ) ≤ 4) le_rfl
      refine hu.trans ?_
      rw [show (64000004 : ℝ) ^ (n + 1) * widthAt μ p hm A =
        16000001 * 4 * (64000004 ^ n * widthAt μ p hm A) by ring]
      exact mul_le_mul_of_nonneg_left hw (by norm_num)
    · intro j hj
      have hh : endpointCost μ p hN (2 ^ n * j) ≤ 2 * (4 ^ n * A) := hi j hj
      rw [show (2 : ℕ) ^ (n + 1) * j = 2 ^ n * j + 2 ^ n * j by ring]
      refine (endpointCost_add hμ p hN hN _ _).trans ?_
      have hpos := (costScale_pos hμ hp hN).trans_le hc
      linarith only [hh, hpos]

/-- The last comparison on p. 44. In particular, one can take V = 4ⁿ A
when the extension factor 2K+2 equals 2ⁿ. -/
theorem outer_width_comparison {hm : 0 < m} (hA : costScale μ p hm ≤ A)
    (n : ℕ) (hM : 0 < M) (he : M = 2 ^ n * m) :
    costScale μ p hM ≤ 4 ^ n * A ∧
    widthAt μ p hm A ≤ widthAt μ p hM (4 ^ n * A) ∧
    (widthAt μ p hM (4 ^ n * A) : ℝ) ≤ 64000004 ^ n * widthAt μ p hm A ∧
    |(firstMin μ p hM : ℝ) - M * ((firstMin μ p hm : ℝ) / m)| ≤
      64000004 ^ n * widthAt μ p hm A := by
  obtain ⟨hc, hw, hi⟩ := dyadic_bands hμ hp hA n hM he
  have hpos : 0 < (2 : ℕ) ^ n := by positivity
  refine ⟨hc, ncard_le_ncard_of_injOn _ hi (fun _ _ _ _ h ↦ Nat.eq_of_mul_eq_mul_left hpos h)
    (costBand_finite hμ hp hM _), hw, ?_⟩
  have h₁ := firstMin_mem hμ hp hc
  have h₂ := hi _ (firstMin_mem hμ hp hA)
  have h₃ := costBand_diameter hμ hp hc h₁ h₂
  have h₄ := costBand_diameter hμ hp hc h₂ h₁
  have hm' : 0 < (m : ℝ) := Int.cast_pos.mpr hm
  have he' : (M : ℝ) * ((firstMin μ p hm : ℝ) / m) =
      (((2 : ℕ) ^ n * firstMin μ p hm : ℕ) : ℝ) := by
    rw [he, Int.cast_mul, Int.cast_pow, Nat.cast_mul, Nat.cast_pow]
    norm_num
    rw [mul_assoc, mul_div_cancel₀ _ hm'.ne']
  rw [he']
  refine le_trans ?_ hw
  rw [abs_le]
  have h₃' := (Nat.cast_le (α := ℝ)).mpr h₃.le
  have h₄' := (Nat.cast_le (α := ℝ)).mpr h₄.le
  rw [Nat.cast_add] at h₃' h₄'
  constructor <;> linarith only [h₃', h₄']

end LPP.LowerTail

