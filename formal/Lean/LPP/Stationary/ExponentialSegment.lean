module

public import LPP.Stationary.Exponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith

/-!
# The segment test and the horizontal lower tail, pp. 34–35

Proved conditional on the comparison of profile integrals. The segment at
site `j` gives an interval integral between two consecutive differences.
Testing against a derivative yields the increment inequality on p. 34.
A negative parameter gives the first probability estimate on p. 35.
-/

@[expose] public section

open MeasureTheory

namespace LPP.Stationary.IncrementTest

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {X : ℕ → Ω → ℝ} {P : ℝ}

/-- Pass from the segment integral to the derivative test. The comparison
on the right uses spatial stationarity of the profile differences. -/
theorem of_interval (hP : 0 < P) (h0 : ∀ᵐ ω ∂μ, X 0 ω = 0)
    (hpos : ∀ j, ∀ᵐ ω ∂μ, 0 ≤ X j ω) (hi : ∀ j, Integrable (X j) μ)
    (hseg : ∀ (j : ℕ) (φ : ℝ → ℝ), Continuous φ → Monotone φ →
      (∃ C : ℝ, ∀ x, |φ x| ≤ C) →
        (∫ ω, (∫ x in X j ω..X (j+1) ω, φ x) ∂μ) ≤ P * ∫ ω, φ (X (j+1) ω) ∂μ) :
    IncrementTest μ X P := by
  refine ⟨hP, h0, hpos, hi, ?_⟩
  intro j F φ hder hc hmono hb
  have he (ω) : (∫ x in X j ω..X (j+1) ω, φ x) = F (X (j+1) ω) - F (X j ω) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hder x)
      (hc.intervalIntegrable _ _)
  simpa only [he] using hseg j φ hc hmono hb

variable [IsProbabilityMeasure μ]

/-- The Chernoff bound on p. 35 with `a = |θ|` and threshold
`t = (p - p') * k + z / 2`. The statement allows all real `t`. -/
theorem left_tail (h : IncrementTest μ X P) (k : ℕ) (t : ℝ) {a : ℝ}
    (ha : 0 ≤ a) (ha' : a ≤ 1 / 2) :
    μ.real {ω | X k ω ≤ P * k - t} ≤ Real.exp (2 * k * a ^ 2 - a / P * t) := by
  have hθ : |-a| ≤ 1 / 2 := by simpa [abs_of_nonneg ha] using ha'
  obtain ⟨hi,hb⟩ := h.mgf k hθ
  have hm := mul_meas_ge_le_integral_of_nonneg
    (.of_forall fun _ => (Real.exp_pos _).le) hi (Real.exp (a / P * t))
  rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _), mul_comm]
  rw [neg_sq] at hb
  refine le_trans ?_ (hm.trans hb)
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro ω hω
  change X k ω ≤ P * k - t at hω
  change Real.exp (a / P * t) ≤ Real.exp (-a * (X k ω - P * k) / P)
  rw [Real.exp_le_exp, div_mul_eq_mul_div, div_le_div_iff_of_pos_right h.positive]
  nlinarith [mul_le_mul_of_nonneg_left hω ha]

end LPP.Stationary.IncrementTest
