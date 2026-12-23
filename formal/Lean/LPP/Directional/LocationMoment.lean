module

public import LPP.Directional.BarrierTail
import Mathlib.Tactic.Ring

/-!
# Integrating a stretched exponential estimate, p. 49

Cover the positive values by shells between successive integer squares.
The resulting second moment is bounded by a convergent series whose
parameters are precisely the constants of the tail estimate.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Real
open scoped ENNReal

namespace LPP.Directional

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {A c C : ℝ} {f : Ω → ℝ}

/-- The constant in the L² bound obtained by summing square levels. -/
def squareTailConstant (c C : ℝ) : ℝ :=
  √(∑' n : ℕ, ((n : ℝ) + 1)^4 * (C * exp (-c*n)))

theorem squareTailConstant_nonneg (c C : ℝ) : 0 ≤ squareTailConstant c C := sqrt_nonneg _

private theorem summable_levels (hc : 0 < c) (C : ℝ) :
    Summable fun n : ℕ => ((n : ℝ) + 1)^4 * (C * exp (-c*n)) := by
  have hs := (summable_nat_add_iff 1).mpr (Real.summable_pow_mul_exp_neg_nat_mul 4 hc)
  refine (hs.mul_right (C * exp c)).congr fun n => ?_
  rw [Nat.cast_add, Nat.cast_one, show -c * ((n : ℝ) + 1) = -c * n + -c by ring, exp_add]
  calc
    _ = ((n : ℝ) + 1)^4 * (C * exp (-c*n)) * (exp (-c) * exp c) := by ring
    _ = _ := by rw [← exp_add, neg_add_cancel, exp_zero, mul_one]

private theorem square_level (hA : 0 < A) {x : ℝ} (hx : 0 < x) :
    ∃ n : ℕ, (n : ℝ)^2 * A < x ∧ x ≤ ((n : ℝ) + 1)^2 * A := by
  obtain ⟨n, he⟩ := Nat.exists_eq_succ_of_ne_zero
    (Nat.ceil_pos.mpr (sqrt_pos.mpr (div_pos hx hA))).ne'
  have hl : n < ⌈√(x / A)⌉₊ := he.symm ▸ Nat.lt_succ_self n
  have hu := Nat.le_ceil (√(x / A))
  rw [he, Nat.cast_succ] at hu
  exact ⟨n, (lt_div_iff₀ hA).mp ((Real.lt_sqrt (Nat.cast_nonneg _)).mp (Nat.lt_ceil.mp hl)),
    (div_le_iff₀ hA).mp (Real.sqrt_le_iff.mp hu).2⟩

omit [IsProbabilityMeasure μ] in
theorem eLpNorm_two_sq (hf : Measurable f) :
    eLpNorm f 2 μ ^ (2 : ℕ) = ∫⁻ ω, ENNReal.ofReal (|f ω|^2) ∂μ := by
  rw [← ENNReal.rpow_two, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num)
    (by finiteness) hf.aestronglyMeasurable, ENNReal.toReal_ofNat, ← ENNReal.rpow_mul,
    show (1 : ℝ) / 2 * 2 = 1 by norm_num, ENNReal.rpow_one]
  simp only [ENNReal.rpow_two, Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_pow (abs_nonneg _)]

/-- Only positive integer square levels are needed. The total probability
bound is used in the first shell. -/
theorem eLpNorm_two_of_square_tail (hf : Measurable f) (hA : 0 < A) (hc : 0 < c)
    (hC : 1 ≤ C) (ht : ∀ n : ℕ, 0 < n →
      μ.real {ω | (n : ℝ)^2 * A < |f ω|} ≤ C * exp (-c*n)) :
    eLpNorm f 2 μ ≤ ENNReal.ofReal (squareTailConstant c C * A) := by
  let E (n : ℕ) := {ω | (n : ℝ)^2 * A < |f ω|}
  let b (n : ℕ) := (((n : ℝ) + 1)^2 * A)^2
  let g (n : ℕ) := (E n).indicator fun _ => ENNReal.ofReal (b n)
  have hE (n : ℕ) : MeasurableSet (E n) :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp hf)
  have hg (n : ℕ) : Measurable (g n) := measurable_const.indicator (hE n)
  have hp (n : ℕ) : μ.real (E n) ≤ C * exp (-c*n) := by
    rcases n.eq_zero_or_pos with rfl | hn
    · simpa using (measureReal_le_one (μ := μ) (s := E 0)).trans hC
    exact ht n hn
  have hb (ω : Ω) : ENNReal.ofReal (|f ω|^2) ≤ ∑' n, g n ω := by
    rcases (abs_nonneg (f ω)).eq_or_lt with h | h
    · simp [← h]
    obtain ⟨n, hn, hu⟩ := square_level hA h
    refine le_trans ?_ (le_tsum (fun n => g n ω) n)
    dsimp only [g]
    rw [indicator_of_mem (show ω ∈ E n from hn)]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (abs_nonneg _) hu _)
  have hC₀ := zero_le_one.trans hC
  have hsum := summable_levels hc C
  have hs : 0 ≤ ∑' n : ℕ, ((n : ℝ) + 1)^4 * (C * exp (-c*n)) :=
    tsum_nonneg fun _ => by positivity
  rw [← ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2), ENNReal.rpow_two,
    ENNReal.rpow_two, eLpNorm_two_sq hf, ← ENNReal.ofReal_pow
      (mul_nonneg (squareTailConstant_nonneg ..) hA.le), mul_pow, squareTailConstant,
    Real.sq_sqrt hs, ← hsum.tsum_mul_right, ENNReal.ofReal_tsum_of_nonneg
      (fun _ => by positivity) (hsum.mul_right (A^2))]
  refine (lintegral_mono hb).trans ?_
  rw [lintegral_tsum fun n => (hg n).aemeasurable]
  refine tsum_le_tsum fun n => ?_
  dsimp only [g]
  rw [lintegral_indicator_const (hE n), ← ofReal_measureReal (measure_ne_top _ _),
    ← ENNReal.ofReal_mul (show 0 ≤ b n from sq_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  refine (mul_le_mul_of_nonneg_left (hp n) (show 0 ≤ b n from sq_nonneg _)).trans_eq ?_
  unfold b
  ring

/-- The first absolute moment is bounded by the same constant under a
probability law. -/
theorem integral_abs_le_of_eLpNorm_two (hf : Measurable f) (hA : 0 ≤ A)
    (h : eLpNorm f 2 μ ≤ ENNReal.ofReal A) :
    (∫ ω, |f ω| ∂μ) ≤ A := by
  have hl := (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    (f := f) (μ := μ)).trans h
  rw [eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable] at hl
  simp only [Real.eNorm_eq_ofReal_abs] at hl
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => abs_nonneg _)
    (continuous_abs.measurable.comp hf).aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal hA hl

end LPP.Directional
