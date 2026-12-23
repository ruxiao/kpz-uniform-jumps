module

public import LPP.Stationary.Moments
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# From the two exponential tests to (3.2), p. 34

Proved with the tests at both signs of `1 / (2 √k)`. The factor `r` in
the moment constant comes from applying the elementary exponential bound
to the absolute deviation divided by `2 r P √k`.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal

namespace LPP.Stationary

variable {Ω : Type*} [MeasurableSpace Ω] {m : Measure Ω} {P : ℝ}

/-- Before subtracting the linear correction of one unit per horizontal step. -/
def horizontalInput (k : ℕ) (s : State) : ℝ := fromZero (k, 0) s + k

/-- An explicit constant for every finite real exponent at least one. -/
def horizontalConstant (P r : ℝ) : ℝ := 2 * r * P * (2 * Real.exp (1 / 2)) ^ r⁻¹

private theorem exp_pair {X : Ω → ℝ} {k : ℕ} (hk : 0 < k) (hP : 0 < P)
    (hm : ∀ θ : ℝ, |θ| ≤ 1 / 2 →
      Integrable (fun ω ↦ Real.exp (θ * X ω / P)) m ∧
      (∫ ω, Real.exp (θ * X ω / P) ∂m) ≤ Real.exp (2 * k * θ ^ 2)) :
    (∫⁻ ω, ENNReal.ofReal (Real.exp (|X ω| / (2 * P * Real.sqrt k))) ∂m) ≤
      ENNReal.ofReal (2 * Real.exp (1 / 2)) := by
  let θ := 1 / (2 * Real.sqrt k)
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hs : (1 : ℝ) ≤ Real.sqrt k := Real.one_le_sqrt.mpr (by exact_mod_cast hk)
  have hs' : 0 < Real.sqrt k := zero_lt_one.trans_le hs
  have hθ : |θ| ≤ 1 / 2 := by
    rw [abs_of_pos (show 0 < θ by unfold θ; positivity)]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hval : 2 * k * θ ^ 2 = 1 / 2 := by
    unfold θ
    rw [div_pow, mul_pow, Real.sq_sqrt hk'.le]
    field_simp
  obtain ⟨h₁, h₁'⟩ := hm θ hθ
  obtain ⟨h₂, h₂'⟩ := hm (-θ) (by simpa using hθ)
  rw [hval] at h₁'
  rw [neg_sq, hval] at h₂'
  let f := fun ω ↦ Real.exp (θ * X ω / P) + Real.exp (-θ * X ω / P)
  have hf : Integrable f m := h₁.add h₂
  have hle : ∀ ω, Real.exp (|X ω| / (2 * P * Real.sqrt k)) ≤ f ω := by
    intro ω
    rcases le_total 0 (X ω) with h | h
    · refine le_trans ?_ (le_add_of_nonneg_right (Real.exp_pos _).le)
      rw [abs_of_nonneg h]
      exact le_of_eq (congrArg Real.exp (by unfold θ; field_simp))
    · refine le_trans ?_ (le_add_of_nonneg_left (Real.exp_pos _).le)
      rw [abs_of_nonpos h]
      exact le_of_eq (congrArg Real.exp (by unfold θ; field_simp))
  refine (lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal (hle ω)).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hf
    (Eventually.of_forall fun ω ↦ (Real.exp_pos _).le.trans (hle ω))]
  apply ENNReal.ofReal_le_ofReal
  unfold f
  rw [integral_add h₁ h₂, two_mul]
  exact add_le_add h₁' h₂'

private theorem power_le_exp (x : ℝ) {t r : ℝ} (ht : 0 < t) (hr : 0 < r) :
    |x| ^ r ≤ (r * t) ^ r * Real.exp (|x| / t) := by
  have he : |x| ≤ (r * t) * Real.exp (|x| / (r * t)) := by
    rw [mul_comm, ← div_le_iff₀ (mul_pos hr ht)]
    exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  have hmul : |x| / (r * t) * r = |x| / t := by field_simp
  simpa only [Real.mul_rpow (mul_pos hr ht).le (Real.exp_pos _).le, ← Real.exp_mul, hmul]
    using Real.rpow_le_rpow (abs_nonneg _) he hr.le

/-- Every positive finite moment follows from the two-sided moment generating
function estimate. No integrability of the target power is assumed. -/
theorem power_bound_of_mgf {X : Ω → ℝ} {k : ℕ} (hk : 0 < k) (hP : 0 < P)
    (hm : ∀ θ : ℝ, |θ| ≤ 1 / 2 →
      Integrable (fun ω ↦ Real.exp (θ * X ω / P)) m ∧
      (∫ ω, Real.exp (θ * X ω / P) ∂m) ≤ Real.exp (2 * k * θ ^ 2))
    {r : ℝ} (hr : 0 < r) :
    (∫⁻ ω, ENNReal.ofReal (|X ω| ^ r) ∂m) ≤
      ENNReal.ofReal (horizontalConstant P r * Real.sqrt k) ^ r := by
  let t := 2 * P * Real.sqrt k
  have ht : 0 < t := by unfold t; positivity
  have hfac : 0 ≤ (r * t) ^ r := Real.rpow_nonneg (mul_pos hr ht).le _
  have he : horizontalConstant P r * Real.sqrt k =
      (r * t) * (2 * Real.exp (1 / 2)) ^ r⁻¹ := by unfold horizontalConstant t; ring
  have hb : 0 ≤ 2 * Real.exp (1 / 2) := by positivity
  rw [he, ENNReal.ofReal_rpow_of_nonneg (by positivity) hr.le,
    Real.mul_rpow (mul_pos hr ht).le (by positivity), Real.rpow_inv_rpow hb hr.ne',
    ENNReal.ofReal_mul hfac]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (exp_pair hk hP hm) bot_le)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun ω ↦ ?_
  rw [← ENNReal.ofReal_mul hfac]
  exact ENNReal.ofReal_le_ofReal (power_le_exp _ ht hr)


/-- Pull back the horizontal increments to the space on which the comparison
was proved. The linear correction cancels before applying the power estimate. -/
theorem horizontal_of_mgf {ν : ProbabilityMeasure State} {p : ℝ} {T : Ω → State}
    (hT : MeasurePreserving T m (ν : Measure State)) {X : ℕ → Ω → ℝ}
    (he : ∀ k, X k =ᵐ[m] (horizontalInput k ∘ T)) (hp : 0 < p + 1)
    (hm : ∀ k : ℕ, ∀ θ : ℝ, |θ| ≤ 1 / 2 →
      Integrable (fun ω ↦ Real.exp (θ * (X k ω - (p + 1) * k) / (p + 1))) m ∧
      (∫ ω, Real.exp (θ * (X k ω - (p + 1) * k) / (p + 1)) ∂m) ≤
        Real.exp (2 * k * θ ^ 2)) :
    HorizontalMoments ν p (horizontalConstant (p + 1)) := by
  intro r hr k hk
  have hr' := zero_lt_one.trans_le hr
  let f := fun s ↦ increment s 0 (k • (1, 0)) - k * p
  have hf : Continuous f := (continuous_increment _ _).sub continuous_const
  have hc : Measurable (fun s ↦ ENNReal.ofReal (|f s| ^ r)) :=
    (hf.abs.rpow_const fun _ ↦ Or.inr hr'.le).measurable.ennreal_ofReal
  rw [moment_bound_iff hr' hf, ← hT.lintegral_comp hc]
  refine le_trans (le_of_eq (lintegral_congr_ae ?_))
    (power_bound_of_mgf (X := fun ω ↦ X k ω - (p + 1) * k) hk hp (hm k) hr')
  filter_upwards [he k] with ω hω
  have heq : k • ((1, 0) : Site) = ((k : ℤ), 0) := by ext <;> simp
  have ha : f (T ω) = X k ω - (p + 1) * k := by
    rw [hω]
    simp only [Function.comp_apply, f, horizontalInput, fromZero, heq]
    ring
  rw [ha]

end LPP.Stationary

