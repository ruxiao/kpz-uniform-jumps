module

public import LPP.Profile.MomentMax
public import LPP.Directional.LocationMoment
import Mathlib.Tactic.Ring

/-! # The centered profile has at most linear variance, p. 52 -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace LPP.Profile
open Stationary Directional Shape

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {ν : ProbabilityMeasure State} {p C : ℝ}

theorem V_nonneg (ν : ProbabilityMeasure State) (d : ℝ) (i : ℤ) : 0 ≤ V ν d i :=
  integral_nonneg fun _ => sq_nonneg _

variable (hmax : MaxBound μ p ν C)
include hmax

theorem memLp_Z_two (i : ℤ) :
    MemLp (Z (Shape.slope μ p) i) 2 (ν : Measure State) := by
  simpa using memLp_Z hmax i (show (1 : ℝ) ≤ 2 by norm_num)

theorem integrable_sq_Z (i : ℤ) :
    Integrable (fun s => Z (Shape.slope μ p) i s ^ 2) (ν : Measure State) :=
  (memLp_Z_two hmax i).integrable_sq

theorem V_le (i : ℤ) : V ν (Shape.slope μ p) i ≤ 4 * C ^ 2 * |(i : ℝ)| := by
  let f := Z (Shape.slope μ p) i
  have hf : Measurable f := measurable_Z _ _
  have he : eLpNorm f 2 (ν : Measure State) ≤ ENNReal.ofReal (|C| * 2 * Real.sqrt |(i : ℝ)|) := by
    have h := eLpNorm_Z hmax i (show (1 : ℝ) ≤ 2 by norm_num)
    norm_num only [ENNReal.ofReal_ofNat] at h
    exact h.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_abs_self _) (by norm_num)) (Real.sqrt_nonneg _)))
  have h := pow_le_pow_left₀ zero_le he 2
  rw [eLpNorm_two_sq hf, ← ENNReal.ofReal_pow (by positivity), mul_pow,
    Real.sq_sqrt (abs_nonneg _), mul_pow, sq_abs, show C ^ 2 * 2 ^ 2 = 4 * C ^ 2 by ring] at h
  simp only [sq_abs] at h
  change (∫ s, f s ^ 2 ∂(ν : Measure State)) ≤ _
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _)
    (hf.pow_const 2).aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) h

/-- Stationarity and the linear second moment bound already force zero
drift for the centered increments, without any separate mean hypothesis. -/
theorem integral_Z_of_maxBound (hν : RecoveringLaw (iidLaw μ) ν) (i : ℤ) :
    (∫ s, Z (Shape.slope μ p) i s ∂(ν : Measure State)) = 0 := by
  let d := Shape.slope μ p
  let a := ∫ s, Z d i s ∂(ν : Measure State)
  have hint (j : ℤ) : Integrable (Z d j) (ν : Measure State) :=
    (memLp_Z_two hmax j).integrable (by norm_num)
  have he (n : ℕ) : (∫ s, Z d ((n : ℤ) * i) s ∂(ν : Measure State)) = n * a := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h := (identDistrib_Z hν d i (n * i)).integral_eq
      rw [integral_sub (hint _) (hint _), ih] at h
      rw [Nat.cast_succ, Nat.cast_succ, add_mul, one_mul, add_comm ((n : ℤ) * i) i]
      rw [sub_eq_iff_eq_add.mp h]
      change a + n * a = _
      ring
  change a = 0
  by_contra ha
  have ha₂ := sq_pos_of_ne_zero ha
  obtain ⟨n, hn⟩ := exists_nat_gt (4 * C ^ 2 * |(i : ℝ)| / a ^ 2)
  have hn' : 0 < (n : ℝ) := lt_of_le_of_lt (by positivity) hn
  have hvar := variance_nonneg (Z d ((n : ℤ) * i)) (ν : Measure State)
  rw [variance_eq_sub (memLp_Z_two hmax _)] at hvar
  have hl : ((n : ℝ) * a) ^ 2 ≤ 4 * C ^ 2 * |(((n : ℤ) * i : ℤ) : ℝ)| := by
    rw [← he]
    exact (sub_nonneg.mp hvar).trans (V_le hmax _)
  rw [Int.cast_mul, Int.cast_natCast, abs_mul, abs_of_pos hn'] at hl
  have hlt := mul_lt_mul_of_pos_left ((div_lt_iff₀ ha₂).mp hn) hn'
  linarith only [hl, hlt]

theorem variance_Z (hν : RecoveringLaw (iidLaw μ) ν) (i : ℤ) :
    variance (Z (Shape.slope μ p) i) (ν : Measure State) = V ν (Shape.slope μ p) i :=
  variance_of_integral_eq_zero (measurable_Z ..).aemeasurable
    (integral_Z_of_maxBound hmax hν i)

end LPP.Profile
