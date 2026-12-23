module

public import LPP.Tube.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exponential moments for path families with a rare high score, p. 46

Split the exponential into integer levels of the normalized score.
At each positive level use the geometric mean of two bounds on the same
event. This also works when the family is empty.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace LPP.Tube

def momentConstant (M : ℝ) := Real.exp (1+M) / (1 - Real.exp (-1))

theorem momentConstant_pos (M : ℝ) : 0 < momentConstant M :=
  div_pos (Real.exp_pos _) (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num)))

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
  {L M b : ℝ}

theorem exp_levels (E : ℕ → Set Ω) (he : ∀ n, MeasurableSet (E n))
    (hl : 0 ≤ L) (hb : 0 ≤ b)
    (hp : ∀ n, ν.real (E n) ≤ L * Real.exp (-2*n))
    {F : Ω → ℝ≥0∞} (hf : ∀ ω, F ω ≤ ENNReal.ofReal b +
      ∑' n : ℕ, (E n).indicator (fun _ => ENNReal.ofReal (Real.exp (n+1+M))) ω) :
    (∫⁻ ω, F ω ∂ν) ≤ ENNReal.ofReal (b + L * momentConstant M) := by
  let f (n : ℕ) := (E n).indicator (fun _ => ENNReal.ofReal (Real.exp (n+1+M)))
  have hme (n : ℕ) : Measurable (f n) := measurable_const.indicator (he n)
  have hc := (momentConstant_pos M).le
  have hr : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hs := (hasSum_geometric_of_lt_one (Real.exp_pos _).le hr).mul_left
    (L * Real.exp (1+M))
  have hx : L * momentConstant M = ∑' n : ℕ, L * Real.exp (1+M) * Real.exp (-1)^n := by
    rw [hs.tsum_eq, momentConstant, div_eq_mul_inv, mul_assoc]
  refine (lintegral_mono hf).trans ?_
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    ENNReal.ofReal_add hb (mul_nonneg hl hc), hx,
    ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hs.summable,
    lintegral_tsum (fun n => (hme n).aemeasurable)]
  refine add_le_add le_rfl (tsum_le_tsum fun n => ?_)
  dsimp only [f]
  rw [lintegral_indicator_const (he n), ← ofReal_measureReal (measure_ne_top ν (E n)),
    ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  apply ENNReal.ofReal_le_ofReal
  refine (mul_le_mul_of_nonneg_left (hp n) (Real.exp_pos _).le).trans_eq ?_
  rw [mul_left_comm, ← Real.exp_add, mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]
  congr 2
  ring

theorem level_bound {x : ℝ} {n : ℕ} (hx : 0 ≤ x) (hl : 0 ≤ L)
    (h₁ : 2 * Real.exp 4 * x ≤ L^2) (h₂ : x ≤ 2 * Real.exp (-4*n)) :
    x ≤ L * Real.exp (-2*((n:ℝ)+1)) := by
  have hsq : x^2 ≤ (L * Real.exp (-2*((n:ℝ)+1)))^2 := by
    apply le_of_mul_le_mul_left _ (show 0 < 2 * Real.exp 4 by positivity)
    have h := mul_le_mul h₁ h₂ hx (sq_nonneg L)
    have he : Real.exp (-4*n) = Real.exp 4 * Real.exp (-2*((n:ℝ)+1))^2 := by
      rw [sq, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    rw [he] at h
    linarith only [h]
  exact le_of_sq_le_sq hsq (by positivity)

end LPP.Tube
