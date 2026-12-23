module

public import LPP.Directional.Sublevel
public import LPP.Directional.Scale
public import LPP.Directional.Regular

/-! # Proposition 4.1, (4.2) and regularity of the shape -/

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace LPP.Directional
open Shape

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

/-- Uniform sublevel estimate (4.2) under (B). -/
theorem sublevel_estimates (hμ : ConditionB μ) : SublevelLower μ :=
  fun hp hI => sublevel_lower hμ hp hI (cost_upper hμ hp hI)

/-- On every compact subinterval of the interior the derivative of G
exists everywhere and is Hölder continuous with exponent one half. -/
theorem cross_regular (hμ : ConditionB μ) :
    (∀ x, 0 < x → DifferentiableAt ℝ (crossSection μ) x) ∧
    ∀ a b : ℝ, 0 < a → a ≤ b → ∃ K : ℝ, 0 < K ∧ ∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
      |deriv (crossSection μ) x - deriv (crossSection μ) y| ≤ K * Real.sqrt |x - y| :=
  ⟨fun _ hx => differentiableAt_crossSection hμ (sublevel_estimates hμ) hx,
    fun _ _ ha hab => deriv_crossSection_holder hμ (sublevel_estimates hμ) ha hab⟩

theorem ordered_contacts (hμ : ConditionB μ) {p q : ℝ}
    (hp : (∫ t, t ∂μ) < p) (hpq : p < q) :
    ∀ a ∈ contacts μ p, ∀ b ∈ contacts μ q, b < a :=
  fun _ ha _ hb => contact_strict_order hμ (sublevel_estimates hμ) hp hpq ha hb

/-- Simplex version, with no sublevel assumption. -/
theorem simplex_regular (hμ : ConditionB μ) :
    (∀ v ∈ Ioo (0:ℝ) 1, DifferentiableAt ℝ (simplex μ) v) ∧
    ∀ a b : ℝ, 0 < a → a ≤ b → b < 1 → ∃ K : ℝ, 0 < K ∧
      ∀ v ∈ Icc a b, ∀ w ∈ Icc a b,
        |deriv (simplex μ) v - deriv (simplex μ) w| ≤ K * Real.sqrt |v - w| :=
  ⟨fun _ hv => differentiableAt_simplex hμ (sublevel_estimates hμ) hv,
    fun _ _ ha hab hb => deriv_simplex_holder hμ (sublevel_estimates hμ) ha hab hb⟩

end LPP.Directional
