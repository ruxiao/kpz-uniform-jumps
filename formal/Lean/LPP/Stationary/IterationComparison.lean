module

public import LPP.Stationary.Iteration
public import LPP.Stationary.TranslationExpectation
public import LPP.Stationary.Terminal

/-!
# From one row to the horizontal increment test

Proved conditional on the one-row comparison, pp. 32–34. Iterating
the finite inequalities bounds the initial sum by one terminal segment.
The affine initial profile gives a lower bound in the limit over columns.
Translating the test function by the increment length then supplies the
comparison for the actual profile law.
-/

@[expose] public section
noncomputable section
open MeasureTheory

namespace LPP.Stationary

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p C : ℝ} {φ : ℝ → ℝ} {i j r : ℤ}
    (hμ : ConditionB μ) (hp : (∫ x, x ∂μ) < p)
include hμ hp

theorem initial_comparison_of_iteration (hφ : Continuous φ) (hm : Monotone φ)
    (hb : ∀ x, |φ x| ≤ C) (hji : j ≤ i)
    (hs : ∀ t s : ℕ, ∃ E : ℤ → ℝ, (∀ r, 0 ≤ E r) ∧ E j = 0 ∧
      ∀ r, E (r+1) + averagedSegment μ φ C p i j t (s+1) r ≤
        averagedSegment μ φ C p i j (t+1) s r + E r) {n : ℕ}
    (hzero : ∀ r, j < r → averagedSegment μ φ C p i j n 0 r = 0) :
    (p + 1) * (C - ∫ ω, φ (profile p (Shape.price μ p) ω (j, -(n : ℤ)) -
      profile p (Shape.price μ p) ω (i, -(n : ℤ))) ∂iid μ) ≤
        averagedSegment μ φ C p i j n 0 j :=
  initial_comparison_of_sum_segmentTravel_le hμ hp hφ hm hb n hji
    (fun _ hR ↦ averagedSegment_le_single hs hzero hR)

theorem averagedSegment_zero_of_ne (hφ : Continuous φ) (hm : Monotone φ)
    (hb : ∀ x, |φ x| ≤ C) (n : ℕ) (hne : j ≠ r) :
    averagedSegment μ φ C p i j n 0 r = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards [ae_optimal hμ hp, hμ.ae_weights] with ω ho hw
  exact segmentTravel_zero_of_ne hφ hm hb
    (ho.translation_bounds hw (translation_price_nonneg hμ hp) n r).1 hne

variable (hs : ∀ (φ : ℝ → ℝ) (C : ℝ) (i j : ℤ), j < i → Continuous φ →
    Monotone φ → (∀ x, |φ x| ≤ C) →
    ∀ t s : ℕ, ∃ E : ℤ → ℝ, (∀ r, 0 ≤ E r) ∧ E j = 0 ∧
      ∀ r, E (r+1) + averagedSegment μ φ C p i j t (s+1) r ≤
        averagedSegment μ φ C p i j (t+1) s r + E r)
include hs

theorem terminalComparison_of_row (n : ℕ) : TerminalComparison μ p n := by
  intro k φ C hφ hm hb
  let ψ := fun x ↦ φ (x + (k + 1 : ℝ))
  have hc : Continuous ψ := hφ.comp (continuous_id.add continuous_const)
  have hm' : Monotone ψ := fun _ _ h ↦ hm (add_le_add h le_rfl)
  have hb' : ∀ x, |ψ x| ≤ C := fun _ ↦ hb _
  have hji : (0 : ℤ) < ((k + 1 : ℕ) : ℤ) := by omega
  have h := initial_comparison_of_iteration hμ hp hc hm' hb' hji.le
    (hs ψ C _ _ hji hc hm' hb') (n := n)
    (fun _ hr ↦ averagedSegment_zero_of_ne hμ hp hc hm' hb' n hr.ne)
  simpa only [averagedSegment, ψ, segmentTravel, output_zero] using h

/-- The finite-time hypothesis needed by `stationary_of_comparison`. -/
theorem profileComparison_of_row : ∀ n : ℕ, 0 < n → ProfileComparison μ p n :=
  fun n _ ↦ (terminalComparison_of_row hμ hp hs n).profileComparison hμ hp

end LPP.Stationary
