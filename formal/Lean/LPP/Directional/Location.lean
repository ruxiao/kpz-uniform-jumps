module

public import LPP.Directional.LocationMoment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Horizontal increments up to a random distance, pp. 49–50

On the event that the radius is at most n² widths, use the deterministic
horizontal maximum over n² widths at moment order n. The exceptional
event is controlled by the given stretched exponential tail. The location
may be arbitrarily dependent on the horizontal profile.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Real
open scoped ENNReal

namespace LPP.Directional

open Stationary

variable {ν : ProbabilityMeasure State} {p q P P' c C : ℝ} {w : ℕ}

theorem horizontalMoments_mono (hh : HorizontalMoments ν p (horizontalConstant P))
    (hPP : P ≤ P') : HorizontalMoments ν p (horizontalConstant P') := by
  intro r hr n hn
  have hr' := zero_lt_one.trans_le hr
  refine (hh r hr n hn).trans (ENNReal.ofReal_le_ofReal ?_)
  unfold horizontalConstant
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hPP (by positivity)) (by positivity)) (by positivity)

/-- The height multiplier used at the integer square thresholds. -/
def locationScale (P : ℝ) := 1 + exp 1 * (128 * max 0 (horizontalFactor P))

theorem locationScale_pos (P : ℝ) : 0 < locationScale P := by
  unfold locationScale
  positivity

/-- The constant depends on the maximal-moment coefficient and the two
location tail constants. -/
def locationConstant (P c C : ℝ) : ℝ :=
  squareTailConstant (min c 1) (C + exp 1) * locationScale P

theorem locationConstant_nonneg (P c C : ℝ) : 0 ≤ locationConstant P c C :=
  mul_nonneg (squareTailConstant_nonneg ..) (locationScale_pos _).le

theorem locationConstant_mono (_hP : 0 ≤ P) (hPP : P ≤ P') (c : ℝ) (_hC : 0 ≤ C) :
    locationConstant P c C ≤ locationConstant P' c C := by
  have ht : horizontalFactor P ≤ horizontalFactor P' := by
    unfold horizontalFactor
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPP (by norm_num))
      (by positivity)
  apply mul_le_mul_of_nonneg_left _ (squareTailConstant_nonneg ..)
  unfold locationScale
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (max_le_max le_rfl ht) (by norm_num)) (by positivity))

private theorem location_level (hs : ∀ z, ν.map (shift z) = ν)
    (hh : HorizontalMoments ν p (horizontalConstant P)) (hP : 0 ≤ P)
    (q : ℝ) (m j : ℤ) (hw : 0 < w) (n : ℕ) (hn : 0 < n) :
    (ν : Measure State).real {s | (n : ℝ)^2 * (locationScale P * √(w : ℝ)) <
        centeredMax p q (j,m) (1,0) (n^2*w) s} ≤ exp (1 - n) := by
  have hL := locationScale_pos P
  refine probability_le_of_eLpNorm (by positivity) fun hr => ?_
  refine (centeredMax_horizontal hs hh hP q (j,m) hr _).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [Nat.cast_mul, Nat.cast_pow, sqrt_mul (by positivity), sqrt_sq (by positivity)]
  have h : 128 * horizontalFactor P ≤ exp (-1) * locationScale P := by
    unfold locationScale
    rw [max_eq_right (horizontalFactor_nonneg hP), mul_add, ← mul_assoc, ← exp_add,
      neg_add_cancel, exp_zero, one_mul]
    exact le_add_of_nonneg_left (by positivity)
  refine le_trans (le_of_eq (by ring :
    128 * horizontalFactor P * (n : ℝ) * (n * √(w : ℝ)) =
      128 * horizontalFactor P * ((n : ℝ)^2 * √(w : ℝ)))) ?_
  refine (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (n : ℝ)^2 * √(w : ℝ))).trans_eq ?_
  ring

/-- A single random radius can control one increment or a maximum over
many selected points. No independence is required. -/
theorem location_square_tail (hs : ∀ z, ν.map (shift z) = ν)
    (hh : HorizontalMoments ν p (horizontalConstant P)) (hP : 0 ≤ P)
    (q : ℝ) (m j : ℤ) (hw : 0 < w) (hC : 0 ≤ C) {R f : State → ℝ}
    (ht : ∀ z : ℝ, 1 ≤ z → (ν : Measure State).real {s | z < R s / w} ≤ C * exp (-c * √z))
    (hd : ∀ᵐ s ∂(ν : Measure State), ∀ k : ℕ, R s ≤ (k : ℝ) →
      |f s| ≤ centeredMax p q (j,m) (1,0) k s) (n : ℕ) (hn : 0 < n) :
    (ν : Measure State).real {s | (n : ℝ)^2 * (locationScale P * √(w : ℝ)) < |f s|} ≤
      (C + exp 1) * exp (-(min c 1)*n) := by
  let E := {s | (n : ℝ)^2 < R s / w}
  let G := {s | (n : ℝ)^2 * (locationScale P * √(w : ℝ)) <
    centeredMax p q (j,m) (1,0) (n^2*w) s}
  have hE : (ν : Measure State).real E ≤ C * exp (-c * n) := by
    have he := ht ((n : ℝ)^2) (one_le_pow₀ (by exact_mod_cast hn))
    rwa [sqrt_sq (Nat.cast_nonneg _)] at he
  refine le_trans ?_ ((measureReal_union_le E G).trans ((add_le_add hE
    (location_level hs hh hP q m j hw n hn)).trans ?_))
  · apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae
    filter_upwards [hd] with s hd'
    intro h
    by_cases he : (n : ℝ)^2 < R s / w
    · exact Or.inl he
    have hu := (div_le_iff₀ (Nat.cast_pos.mpr hw : (0 : ℝ) < w)).mp (not_lt.mp he)
    exact Or.inr (lt_of_lt_of_le h (hd' (n^2*w) (by simpa only [Nat.cast_mul, Nat.cast_pow])))
  · rw [add_mul, ← exp_add]
    refine add_le_add (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) (Nat.cast_nonneg _))) hC)
      (exp_le_exp.mpr ?_)
    linarith only [mul_le_mul_of_nonneg_right (min_le_right c 1) (Nat.cast_nonneg (α := ℝ) n)]

theorem location_L2 (hs : ∀ z, ν.map (shift z) = ν)
    (hh : HorizontalMoments ν p (horizontalConstant P)) (hP : 0 ≤ P)
    (q : ℝ) (m j : ℤ) (hw : 0 < w) (hc : 0 < c) (hC : 0 ≤ C) {R f : State → ℝ}
    (hf : Measurable f)
    (ht : ∀ z : ℝ, 1 ≤ z → (ν : Measure State).real {s | z < R s / w} ≤ C * exp (-c * √z))
    (hd : ∀ᵐ s ∂(ν : Measure State), ∀ k : ℕ, R s ≤ (k : ℝ) →
      |f s| ≤ centeredMax p q (j,m) (1,0) k s) :
    eLpNorm f 2 (ν : Measure State) ≤ ENNReal.ofReal (locationConstant P c C * √(w : ℝ)) := by
  have hL := locationScale_pos P
  have hC' : 1 ≤ C + exp 1 := (one_le_exp zero_le_one).trans (le_add_of_nonneg_left hC)
  rw [locationConstant, mul_assoc]
  exact eLpNorm_two_of_square_tail hf (by positivity) (lt_min hc zero_lt_one) hC'
    (location_square_tail hs hh hP q m j hw hC ht hd)

theorem location_mean (hs : ∀ z, ν.map (shift z) = ν)
    (hh : HorizontalMoments ν p (horizontalConstant P)) (hP : 0 ≤ P)
    (q : ℝ) (m j : ℤ) (hw : 0 < w) (hc : 0 < c) (hC : 0 ≤ C) {R f : State → ℝ}
    (hf : Measurable f)
    (ht : ∀ z : ℝ, 1 ≤ z → (ν : Measure State).real {s | z < R s / w} ≤ C * exp (-c * √z))
    (hd : ∀ᵐ s ∂(ν : Measure State), ∀ k : ℕ, R s ≤ (k : ℝ) →
      |f s| ≤ centeredMax p q (j,m) (1,0) k s) :
    (∫ s, |f s| ∂(ν : Measure State)) ≤ locationConstant P c C * √(w : ℝ) :=
  integral_abs_le_of_eLpNorm_two hf (mul_nonneg (locationConstant_nonneg ..) (sqrt_nonneg _))
    (location_L2 hs hh hP q m j hw hc hC hf ht hd)

end LPP.Directional
