module

public import LPP.Stationary.Vertical
public import LPP.Stationary.ProfileTest
public import LPP.Stationary.Comparison

/-! # From the finite-time comparison to stationary increments, Lemma 3.1

All distributions below are constructed from the given weight law.
The remaining internal hypothesis is the test inequality on pp. 32–34.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology

namespace LPP.Stationary

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : ℝ}

theorem stationary_of_comparison (hμ : ConditionB μ) (hp : (∫ t, t ∂μ) < p)
    (hc : ∀ n : ℕ, 0 < n → ProfileComparison μ p n) :
    ∃ ν : ProbabilityMeasure State, RecoveringLaw (iidLaw μ) ν ∧
      HorizontalMoments ν p (horizontalConstant (p+1)) ∧
      (∀ v, Integrable (fromZero v) (ν : Measure State)) ∧
      (∀ x y : Site, (∫ s, increment s x y ∂(ν : Measure State)) =
        p * (y - x).1 + Shape.price μ p * (y - x).2) ∧
      (∀ᵐ s ∂(ν : Measure State), ∀ γ, RecoveringPath s γ → ∀ z,
        AccumulationDirection γ z → 0 < z.2 ∧
          ∃ ρ ∈ Shape.contacts μ p, z = z.2 • (ρ, (1 : ℝ))) := by
  apply (profile_translates hμ hp).exists_limit hμ rfl hp _ (average_vertical hμ hp)
  apply HorizontalMoments.average
  intro n
  apply IncrementTest.horizontal
  apply profile_increment_test hμ hp
  rcases n.eq_zero_or_pos with rfl | hn
  · exact profileComparison_zero hμ hp
  · exact hc n hn

end LPP.Stationary
