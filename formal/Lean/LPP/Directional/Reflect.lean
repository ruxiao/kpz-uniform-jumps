module

public import LPP.Directional.ReflectMoments
public import LPP.Directional.Location
public import LPP.LowerTail.ScalesWidth

/-!
# Uniform maximal moment estimates in all three directions, (4.3)

The two labels of the support plane vary in opposite orders. On a compact
interval of horizontal labels the upper endpoint and the dual of the lower
endpoint suffice to give one constant for all three directions.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace LPP.Directional
open Stationary Shape

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p₀ p₁ : ℝ}

/-- Directional limit input for the reflection argument. -/
abbrev ContactLaws (μ : Measure ℝ) [IsProbabilityMeasure μ] : Prop :=
  ∀ {p : ℝ}, (∫ t, t ∂μ) < p →
    ∃ ν : ProbabilityMeasure State, RecoveringLaw (iidLaw μ) ν ∧
      HorizontalMoments ν p (horizontalConstant (p+1)) ∧
      (∀ v, Integrable (fromZero v) (ν : Measure State)) ∧
      (∀ x y : Site, (∫ s, increment s x y ∂(ν : Measure State)) =
        p * (y-x).1 + price μ p * (y-x).2) ∧ HasContactLimits μ p ν

/-- The estimate applies to every given law with horizontal moments and
simultaneous contact limits. Only the dual law is chosen in this proof. -/
theorem uniform_maximal (hμ : ConditionB μ) (hlimit : ContactLaws μ)
    (hp₀ : (∫ t, t ∂μ) < p₀) (hI : p₀ ≤ p₁) :
    ∃ C : ℝ, 0 < C ∧ ∀ p ∈ Icc p₀ p₁, ∀ {ν : ProbabilityMeasure State},
      RecoveringLaw (iidLaw μ) ν → HorizontalMoments ν p (horizontalConstant (p+1)) →
      HasContactLimits μ p ν → ∀ x u : Site, u = (1,0) ∨ u = (0,1) ∨ u = (1,-1) →
      ∀ r : ℝ, 1 ≤ r → ∀ k : ℕ,
        eLpNorm (centeredMax p (price μ p) x u k) (ENNReal.ofReal r)
          (ν : Measure State) ≤ ENNReal.ofReal (C * r * Real.sqrt k) := by
  let P := max (p₁ + 1) (price μ p₀ + 1)
  have hP : 0 < P := by
    have hp₁ : 0 < p₁ := (LowerTail.label_pos hμ hp₀).trans_le hI
    exact lt_of_lt_of_le (by positivity : 0 < p₁ + 1) (le_max_left _ _)
  refine ⟨128 * (2 * horizontalFactor P), by unfold horizontalFactor; positivity, ?_⟩
  intro p hp ν hν hh h x u hu r hr k
  have hp' := hp₀.trans_le hp.1
  obtain ⟨ν',hν',hh',_,_,h'⟩ := hlimit (mean_lt_price hμ hp')
  have hpP : p + 1 ≤ P := (add_le_add_left hp.2 1).trans (le_max_left _ _)
  have hqP : price μ p + 1 ≤ P :=
    (add_le_add_left (price_antitone hμ hp₀ hp' hp.1) 1).trans (le_max_right _ _)
  exact reflected_maximal hμ hp' hν hν' h h' (horizontalMoments_mono hh hpP)
    (horizontalMoments_mono hh' hqP) hP.le x hu hr k

/-- The statement of (4.3), retaining the original law and its limits. -/
theorem contact_laws_maximal (hμ : ConditionB μ) (hlimit : ContactLaws μ)
    (hp₀ : (∫ t, t ∂μ) < p₀) (hI : p₀ ≤ p₁) :
    ∃ C : ℝ, 0 < C ∧ ∀ p ∈ Icc p₀ p₁, ∃ ν : ProbabilityMeasure State,
      RecoveringLaw (iidLaw μ) ν ∧ HorizontalMoments ν p (horizontalConstant (p+1)) ∧
      (∀ v, Integrable (fromZero v) (ν : Measure State)) ∧
      (∀ x y : Site, (∫ s, increment s x y ∂(ν : Measure State)) =
        p * (y-x).1 + price μ p * (y-x).2) ∧
      HasContactLimits μ p ν ∧
      ∀ x u : Site, u = (1,0) ∨ u = (0,1) ∨ u = (1,-1) →
      ∀ r : ℝ, 1 ≤ r → ∀ k : ℕ,
        eLpNorm (centeredMax p (price μ p) x u k) (ENNReal.ofReal r)
          (ν : Measure State) ≤ ENNReal.ofReal (C * r * Real.sqrt k) := by
  obtain ⟨C,hC,H⟩ := uniform_maximal hμ hlimit hp₀ hI
  refine ⟨C,hC,?_⟩
  intro p hp
  obtain ⟨ν,hν,hh,hi,he,h⟩ := hlimit (hp₀.trans_le hp.1)
  exact ⟨ν,hν,hh,hi,he,h,H p hp hν hh h⟩

end LPP.Directional
