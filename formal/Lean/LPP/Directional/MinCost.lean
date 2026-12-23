module

public import LPP.Directional.MinCostMean
import Mathlib.Tactic.Linarith

/-!
# The minimum expected cost, p. 50

Use (3.13) for the free median. Removing an exceptional event of probability
at most 1/32 leaves an endpoint score bounded below with probability at
least 1/32. The fixed-endpoint cost estimate (3.6) finishes the argument.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace LPP.Directional
open LowerTail Shape

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p p₀ p₁ D : ℝ} {m : ℤ}

private theorem median_event {Ω : Type*} [MeasurableSpace Ω] {π : Measure Ω}
    [IsProbabilityMeasure π] {U R : Ω → ℝ} {d M : ℝ}
    (hM : 0 < M) (hi : Integrable (fun ω => max 0 (U ω)) π)
    (he : (∫ ω, max 0 (U ω) ∂π) ≤ M)
    (h : 1/16 ≤ π.real {ω | -(16*d) ≤ R ω + U ω}) :
    1/32 ≤ π.real {ω | -(16*d + 32*M) ≤ R ω} := by
  let E := {ω | 32*M ≤ max 0 (U ω)}
  let G := {ω | -(16*d + 32*M) ≤ R ω}
  have hE : π.real E ≤ 1/32 := by
    apply le_of_mul_le_mul_left _ (show 0 < 32*M by positivity)
    exact (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => le_max_left _ _)
      hi (32*M)).trans (he.trans_eq (by ring))
  have hh : 1/16 ≤ π.real G + π.real E := by
    refine h.trans ((measureReal_mono ?_).trans (measureReal_union_le G E))
    intro ω hω
    change -(16*d) ≤ R ω + U ω at hω
    by_cases he' : ω ∈ E
    · exact Or.inr he'
    have hu : U ω < 32*M := lt_of_le_of_lt (le_max_right _ _) (lt_of_not_ge he')
    exact Or.inl (show -(16*d + 32*M) ≤ R ω by linarith only [hω, hu])
  change 1/32 ≤ π.real G
  linarith only [hE,hh]

/-- The cost at the median itself admits this estimate. -/
theorem median_cost_of_mean (hμ : ConditionB μ) (hp : (∫ x, x ∂μ) < p)
    (hm : 0 < m) (hD : 0 ≤ D)
    (h : let M := fun ω => max 0 (freeStartMax p (price μ p) hm (200000000 * width μ p hm) ω)
         Integrable M (iid μ) ∧ (∫ ω, M ω ∂iid μ) ≤
           freeAbsMean μ p hm + D * Real.sqrt (width μ p hm)) :
    endpointCost μ p hm (freeMedian μ p hm) ≤
      10240 * freeAbsMean μ p hm + 4096 * D * Real.sqrt (width μ p hm) := by
  have hd := freeAbsMean_pos hμ hp hm
  have ht := median_event (by positivity) h.1 h.2 (freeMedian_cross hμ hp hm)
  have hc := endpoint_cost_bound hμ hp hm (Int.natCast_nonneg (freeMedian μ p hm))
    (by positivity) (by norm_num : (0:ℝ) < 1/32) ht
  refine hc.trans ?_
  norm_num [div_eq_mul_inv]
  linarith

/-- The cost scale is controlled by the free absolute mean and the square
root of the width, uniformly on compact price intervals. -/
theorem costScale_le_freeAbsMean_add_sqrt_width (hμ : ConditionB μ)
    (hp₀ : (∫ x, x ∂μ) < p₀) (hI : p₀ ≤ p₁) :
    ∃ C : ℝ, 0 < C ∧ ∀ p ∈ Icc p₀ p₁, ∀ {m : ℤ} (hm : 0 < m),
      costScale μ p hm ≤ C * (freeAbsMean μ p hm + Real.sqrt (width μ p hm)) := by
  obtain ⟨D,hD,ht⟩ := uniform_freeStartMax_mean hμ hp₀ hI 200000000
  refine ⟨10241 + 4096*D, by positivity, ?_⟩
  intro p hp m hm
  have hp' := hp₀.trans_le hp.1
  have he := (minCost_le hμ hp' hm _).trans (median_cost_of_mean hμ hp' hm hD (ht p hp hm))
  unfold costScale
  linarith only [he, mul_nonneg hD (freeAbsMean_pos hμ hp' hm).le,
    Real.sqrt_nonneg (width μ p hm)]

end LPP.Directional
