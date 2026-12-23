module

public import LPP.Directional.MaximalHorizontal
public import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tail bounds for the horizontal maximum, p. 49

Use the order `r` in Markov's inequality when the norm at that order
is at most the threshold divided by `e`. With shells of radii `(n+1)² w`,
the available order is a constant times `√z + n`.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Real
open scoped ENNReal

namespace LPP.Directional

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {r T ε z B c A : ℝ} {w : ℕ}

/-- Markov with a variable real moment. For orders below one the probability
bound by one suffices. -/
theorem probability_le_of_eLpNorm {f : Ω → ℝ} (hT : 0 < T)
    (h : 1 ≤ r → eLpNorm f (ENNReal.ofReal r) μ ≤ ENNReal.ofReal (exp (-1) * T)) :
    μ.real {ω | T < f ω} ≤ exp (1 - r) := by
  rcases le_total r 1 with hr | hr
  · exact measureReal_le_one.trans (one_le_exp (sub_nonneg.mpr hr))
  have hr' := zero_lt_one.trans_le hr
  have ht := (ENNReal.ofReal_pos.mpr hT).ne'
  have hb := meas_ge_le_mul_pow_eLpNorm_eNorm μ (f := f)
    (ENNReal.ofReal_pos.mpr hr').ne' ENNReal.ofReal_ne_top ht
    (fun hh => (ENNReal.ofReal_ne_top hh).elim)
  rw [ENNReal.toReal_ofReal hr'.le, ← ENNReal.mul_rpow_of_nonneg _ _ hr'.le] at hb
  have hv : (ENNReal.ofReal T)⁻¹ * eLpNorm f (ENNReal.ofReal r) μ ≤ ENNReal.ofReal (exp (-1)) := by
    refine (mul_le_mul_right (h hr) _).trans_eq ?_
    rw [ENNReal.ofReal_mul (exp_pos _).le, mul_comm _ (ENNReal.ofReal T),
      ← mul_assoc, ENNReal.inv_mul_cancel ht ENNReal.ofReal_ne_top, one_mul]
  have hh := hb.trans (ENNReal.rpow_le_rpow hv hr'.le)
  rw [ENNReal.ofReal_rpow_of_nonneg (exp_pos _).le hr'.le, ← exp_mul] at hh
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
    ((ENNReal.toReal_le_of_le_ofReal (exp_pos _).le hh).trans (exp_le_exp.mpr (by linarith)))
  intro ω hω
  rw [mem_ofPred, Real.eNorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal ((show T < f ω from hω).le.trans (le_abs_self _))

/-- Summing the shell probabilities leaves the factor `exp(-c * √z)`. -/
theorem barrier_sum (hc : 0 < c) {S : Set Ω} (E : ℕ → Set Ω)
    (hs : S ⊆ ⋃ n, E n)
    (he : ∀ n : ℕ, μ.real (E n) ≤ exp (1 - c * (√z + n))) :
    μ.real S ≤ exp 1 / (1 - exp (-c)) * exp (-c * √z) := by
  have hr : exp (-c) < 1 := exp_lt_one_iff.mpr (neg_neg_of_pos hc)
  have hd := sub_pos.mpr hr
  let b := exp 1 * exp (-c * √z)
  have hb : 0 < b := by unfold b; positivity
  have hg := (hasSum_geometric_of_lt_one (exp_pos _).le hr).mul_left b
  have hv : exp 1 / (1 - exp (-c)) * exp (-c * √z) =
      ∑' n : ℕ, b * exp (-c) ^ n := by
    rw [hg.tsum_eq]
    unfold b
    rw [div_eq_mul_inv]
    ring
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ exp 1 / (1 - exp (-c)) *
    exp (-c * √z))).mp
  rw [ofReal_measureReal, hv, ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hg.summable]
  refine (measure_mono hs).trans ((measure_iUnion_le E).trans (tsum_le_tsum fun n => ?_))
  rw [← ofReal_measureReal (measure_ne_top μ (E n))]
  refine ENNReal.ofReal_le_ofReal ((he n).trans_eq ?_)
  unfold b
  rw [← exp_nat_mul, ← exp_add, ← exp_add]
  congr 1
  ring

theorem barrier_shell_index (hw : 0 < w) (y j : ℤ) :
    ∃ n : ℕ, (n : ℝ) ^ 2 ≤ |(y : ℝ) - j| / w ∧
      |y - j| ≤ (((n + 1) ^ 2 * w : ℕ) : ℤ) := by
  let x := |(y : ℝ) - j| / w
  have hx : 0 ≤ x := by unfold x; positivity
  let n := ⌊√x⌋₊
  have hl : (n : ℝ) ≤ √x := Nat.floor_le (sqrt_nonneg _)
  have hu : √x < (n : ℝ) + 1 := Nat.lt_floor_add_one _
  refine ⟨n, (Real.le_sqrt (Nat.cast_nonneg _) hx).mp hl, ?_⟩
  have hh := (Real.sqrt_le_iff.mp hu.le).2
  have hw' : 0 < (w : ℝ) := by exact_mod_cast hw
  have h := (div_le_iff₀ hw').mp hh
  exact_mod_cast h

private theorem shell_order_bound (hε : 0 < ε) (hz : 1 ≤ z) (d : ℝ) :
    min 1 ε * ((√z + d) * (d + 1)) ≤ 4 * (z + ε * d ^ 2) := by
  have hs := Real.sq_sqrt (zero_le_one.trans hz)
  have h : (√z + d) * (d + 1) ≤ 4 * (z + d ^ 2) := by
    linarith only [sq_nonneg (√z - d), sq_nonneg (√z - 1), sq_nonneg (d - 1),
      hs, hz, sq_nonneg d]
  have ht := mul_le_mul_of_nonneg_left h (le_min zero_le_one hε.le)
  linarith only [ht, mul_le_mul_of_nonneg_right (min_le_left (1 : ℝ) ε) (zero_le_one.trans hz),
    mul_le_mul_of_nonneg_right (min_le_right (1 : ℝ) ε) (sq_nonneg d)]

/-- The moment order `c * (√z + n)` works for the shell of index `n`. -/
theorem barrier_moment_order (ha : √(w : ℝ) ≤ A)
    (hsmall : 4 * B * c ≤ exp (-1) * min 1 ε)
    (hε : 0 < ε) (hz : 1 ≤ z) (n : ℕ) :
    B * (c * (√z + n)) * √(↑((n + 1) ^ 2 * w : ℕ) : ℝ) ≤
      exp (-1) * ((z + ε * (n : ℝ) ^ 2) * A) := by
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have ht := shell_order_bound hε hz n
  have hs := mul_le_mul_of_nonneg_right hsmall
    (show 0 ≤ (√z + n) * ((n : ℝ) + 1) by positivity)
  have h : B * c * ((√z + n) * ((n : ℝ) + 1)) ≤ exp (-1) * (z + ε * (n : ℝ) ^ 2) := by
    linarith only [hs, mul_le_mul_of_nonneg_left ht (exp_pos (-1)).le]
  have hz' := zero_lt_one.trans_le hz
  rw [← mul_assoc (exp (-1))]
  refine le_trans ?_ (mul_le_mul h ha (sqrt_nonneg _) (by positivity))
  exact le_of_eq (by ring)

end LPP.Directional
