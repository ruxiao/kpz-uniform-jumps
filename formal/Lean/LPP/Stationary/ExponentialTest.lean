module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Exponential tests for the horizontal increments, p. 34

The input inequality uses bounded continuous nondecreasing derivatives.
Proved. Continuing the exponential by its tangent at a positive level
produces such a derivative. The test itself grows at most linearly and
the comparison loses at most a factor of `1 / (1 - θ)` per site.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology

namespace LPP.Stationary

/-- The increment test on p. 34 after the comparison of profile integrals.
Here `X j` is the difference of the two unadjusted heights at distance `j`. -/
structure IncrementTest {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → Ω → ℝ) (P : ℝ) : Prop where
  positive : 0 < P
  zero : ∀ᵐ ω ∂μ, X 0 ω = 0
  nonneg : ∀ j, ∀ᵐ ω ∂μ, 0 ≤ X j ω
  integrable : ∀ j, Integrable (X j) μ
  test : ∀ (j : ℕ) (F φ : ℝ → ℝ), (∀ x, HasDerivAt F (φ x) x) →
    Continuous φ → Monotone φ → (∃ C : ℝ, ∀ x, |φ x| ≤ C) →
      (∫ ω, F (X (j+1) ω) - F (X j ω) ∂μ) ≤ P * ∫ ω, φ (X (j+1) ω) ∂μ

namespace IncrementTest

/-- Continue `exp` by the tangent line above the cutoff. -/
def tangentExp (N : ℕ) (x : ℝ) : ℝ :=
  if x ≤ N then Real.exp x else Real.exp N * (x - N + 1)

theorem tangentExp_eq {N : ℕ} {x : ℝ} (h : x ≤ N) :
    tangentExp N x = Real.exp x := ite_eq_left h

private theorem tangentExp_eq_linear {N : ℕ} {x : ℝ} (h : (N : ℝ) ≤ x) :
    tangentExp N x = Real.exp N * (x - N + 1) := by
  rcases h.eq_or_lt with rfl | h
  · simp [tangentExp]
  · exact ite_eq_right h.not_ge

theorem tangentExp_nonneg (N : ℕ) (x : ℝ) : 0 ≤ tangentExp N x := by
  rcases le_total x (N : ℝ) with h | h
  · rw [tangentExp_eq h]
    exact (Real.exp_pos _).le
  · rw [tangentExp_eq_linear h]
    exact mul_nonneg (Real.exp_pos _).le (by linarith)

private theorem tangentExp_bound (N : ℕ) (x : ℝ) :
    tangentExp N x ≤ Real.exp N * (|x| + 1) := by
  rcases le_total x (N : ℝ) with h | h
  · rw [tangentExp_eq h]
    exact (Real.exp_le_exp.mpr h).trans (le_mul_of_one_le_right (Real.exp_pos _).le
      (le_add_of_nonneg_left (abs_nonneg _)))
  · rw [tangentExp_eq_linear h]
    exact mul_le_mul_of_nonneg_left
      (add_le_add_left ((sub_le_self x (Nat.cast_nonneg _)).trans (le_abs_self _)) _)
      (Real.exp_pos _).le

theorem tangentExp_deriv (N : ℕ) (x : ℝ) :
    HasDerivAt (tangentExp N) (Real.exp (min x N)) x := by
  have hl (t : ℝ) :
      HasDerivAt (fun y => Real.exp N * (y - N + 1)) (Real.exp N) t := by
    simpa only [mul_one] using
      (((hasDerivAt_id' t).sub_const (N : ℝ)).add_const 1).const_mul (Real.exp N)
  rcases lt_trichotomy x (N : ℝ) with h | rfl | h
  · rw [min_eq_left h.le]
    apply (Real.hasDerivAt_exp x).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds h] with y hy
    exact tangentExp_eq (le_of_lt hy)
  · rw [min_self, ← hasDerivWithinAt_univ, ← Iic_union_Ici (a := (N : ℝ))]
    apply HasDerivWithinAt.union
    · exact (Real.hasDerivAt_exp (N : ℝ)).hasDerivWithinAt.congr
        (fun _ h => tangentExp_eq h) (tangentExp_eq le_rfl)
    · exact (hl N).hasDerivWithinAt.congr
        (fun _ h => tangentExp_eq_linear h) (tangentExp_eq_linear le_rfl)
  · rw [min_eq_right h.le]
    apply (hl x).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds h] with y hy
    exact tangentExp_eq_linear (le_of_lt hy)

private def slope (N : ℕ) (a x : ℝ) : ℝ := Real.exp (min (a * x) N) * a

private theorem deriv_scaled (N : ℕ) (a x : ℝ) :
    HasDerivAt (fun t => tangentExp N (a * t)) (slope N a x) x := by
  simpa only [slope, mul_one, Function.comp_def] using
    (tangentExp_deriv N (a * x)).comp x ((hasDerivAt_id' x).const_mul a)

private theorem continuous_slope (N : ℕ) (a : ℝ) : Continuous (slope N a) := by
  unfold slope
  fun_prop

private theorem monotone_slope (N : ℕ) (a : ℝ) : Monotone (slope N a) := by
  intro x y hxy
  unfold slope
  rcases le_total 0 a with ha | ha
  · exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (min_le_min (mul_le_mul_of_nonneg_left hxy ha) le_rfl)) ha
  · exact mul_le_mul_of_nonpos_right (Real.exp_le_exp.mpr
      (min_le_min (mul_le_mul_of_nonpos_left hxy ha) le_rfl)) ha

private theorem bound_slope (N : ℕ) (a x : ℝ) : |slope N a x| ≤ Real.exp N * |a| := by
  rw [slope, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (min_le_right _ _)) (abs_nonneg _)

private theorem scaled_ineq (N : ℕ) {P x : ℝ} (hP : 0 < P) (hx : 0 ≤ x) (θ : ℝ) :
    P * slope N (θ / P) x ≤ θ * tangentExp N (θ / P * x) := by
  rw [slope, show P * (Real.exp (min (θ / P * x) N) * (θ / P)) =
      θ * Real.exp (min (θ / P * x) N) by field_simp]
  rcases le_total (θ / P * x) (N : ℝ) with h | h
  · rw [min_eq_left h, tangentExp_eq h]
  · rw [min_eq_right h, tangentExp_eq_linear h]
    by_cases ht : 0 ≤ θ
    · exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right
        (Real.exp_pos _).le (by linarith)) ht
    · have h' := mul_nonpos_of_nonpos_of_nonneg
        (div_nonpos_of_nonpos_of_nonneg (le_of_not_ge ht) hP.le) hx
      have he := le_antisymm h (h'.trans (Nat.cast_nonneg _))
      rw [he, sub_self, zero_add, mul_one]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : ℕ → Ω → ℝ} {P θ : ℝ}

theorem integrable_tangentExp {Y : Ω → ℝ} (hY : Integrable Y μ) (N : ℕ) (a : ℝ) :
    Integrable (fun ω => tangentExp N (a * Y ω)) μ := by
  have hc : Continuous (fun x => tangentExp N (a * x)) :=
    continuous_iff_continuousAt.mpr fun x => (deriv_scaled N a x).continuousAt
  apply (((hY.const_mul a).abs.add (integrable_const 1)).const_mul (Real.exp N)).mono'
    (hc.measurable.comp_aemeasurable hY.aemeasurable).aestronglyMeasurable
  filter_upwards with ω
  simp only [Function.comp_apply, Pi.add_apply]
  rw [Real.norm_eq_abs, abs_of_nonneg (tangentExp_nonneg _ _)]
  exact tangentExp_bound _ _

private theorem test_step (h : IncrementTest μ X P) (j N : ℕ) (θ : ℝ) :
    (1 - θ) * (∫ ω, tangentExp N (θ / P * X (j+1) ω) ∂μ) ≤
      ∫ ω, tangentExp N (θ / P * X j ω) ∂μ := by
  let a := θ / P
  let F (x : ℝ) := tangentExp N (a * x)
  have hi (j) : Integrable (fun ω => F (X j ω)) μ :=
    integrable_tangentExp (h.integrable j) N a
  have hd : Integrable (fun ω => slope N a (X (j+1) ω)) μ := by
    refine (integrable_const (Real.exp N * |a|)).mono'
      ((continuous_slope N a).measurable.comp_aemeasurable
        (h.integrable (j+1)).aemeasurable).aestronglyMeasurable ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs]
    exact bound_slope N a _
  have ht := h.test j F (slope N a) (deriv_scaled N a) (continuous_slope N a)
    (monotone_slope N a) ⟨_,bound_slope N a⟩
  rw [integral_sub (hi _) (hi _)] at ht
  have haux := integral_mono_ae (hd.const_mul P) ((hi (j+1)).const_mul θ)
    ((h.nonneg (j+1)).mono fun _ hx => scaled_ineq N h.positive hx θ)
  rw [integral_const_mul, integral_const_mul] at haux
  change (1 - θ) * (∫ ω, F (X (j+1) ω) ∂μ) ≤ ∫ ω, F (X j ω) ∂μ
  linarith only [ht, haux]

/-- Proved under the increment test. The bound is independent of the cutoff. -/
theorem truncated_mgf (h : IncrementTest μ X P) (k N : ℕ) (hθ : θ < 1) :
    (∫ ω, tangentExp N (θ / P * X k ω) ∂μ) ≤ (1 - θ)⁻¹ ^ k := by
  induction k with
  | zero =>
    have he : (fun ω => tangentExp N (θ / P * X 0 ω)) =ᵐ[μ] fun _ => 1 := by
      filter_upwards [h.zero] with ω hω
      rw [hω, mul_zero, tangentExp_eq (Nat.cast_nonneg _), Real.exp_zero]
    rw [integral_congr_ae he, integral_const, probReal_univ, one_smul, pow_zero]
  | succ j ih =>
    rw [pow_succ', le_inv_mul_iff₀ (sub_pos.mpr hθ)]
    exact (h.test_step j N θ).trans ih

end IncrementTest

end LPP.Stationary
