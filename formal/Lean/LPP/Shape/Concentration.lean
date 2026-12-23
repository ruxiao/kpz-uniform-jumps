module

public import LPP.Shape.LayerProduct
public import LPP.Shape.McDiarmid

/-! # Concentration and simultaneous ray limits from condition (B), p. 30 -/

@[expose] public section
open MeasureTheory Filter Topology
open scoped ENNReal

namespace LPP.Shape

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

theorem concentration (hμ : ConditionB μ) : Concentration μ :=
  concentration_of_bounded_differences hμ @bounded_differences

theorem passage_tail (hμ : ConditionB μ) {x y : Site} (h : x ≤ y) (hl : layer x < layer y)
    {t : ℝ} (ht : 0 ≤ t) :
    iid μ {ω | t < |passage ω h - meanPassage μ h|} ≤
      ENNReal.ofReal (2 * Real.exp (-2 * t ^ 2 / ((layer y - layer x : ℤ) : ℝ))) := by
  rcases ht.eq_or_lt with rfl | ht
  · refine (prob_le_one).trans ?_
    norm_num
  exact concentration hμ h hl t ht

theorem rayLimits_of_conditionB (hμ : ConditionB μ) :
    ∀ᵐ ω ∂iid μ, RayLimits μ ω :=
  ae_rayLimits hμ (concentration hμ)

theorem interior_of_conditionB (hμ : ConditionB μ) :
    ∀ᵐ ω ∂iid μ, ∀ (x u : Site) (h₁ : 0 < u.1) (h₂ : 0 < u.2)
      (a : ℝ), 0 < a → ∀ (v : ℕ → Site) (hv : ∀ n, 0 ≤ v n),
      Tendsto (fun n ↦ ((v n).1 : ℝ) / n) atTop (𝓝 (a * u.1)) →
      Tendsto (fun n ↦ ((v n).2 : ℝ) / n) atTop (𝓝 (a * u.2)) →
      Tendsto (fun n : ℕ ↦ score ω x (hv n) / n)
        atTop (𝓝 (a * g μ (show 0 ≤ u from ⟨h₁.le, h₂.le⟩))) :=
  ae_interior hμ (concentration hμ)

end LPP.Shape
