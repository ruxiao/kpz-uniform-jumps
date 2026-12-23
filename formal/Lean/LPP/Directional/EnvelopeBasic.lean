module

public import LPP.Tube.Uniform
public import LPP.LowerTail.ScalesRegular
public import LPP.LowerTail.ShortMedian
import Mathlib.Tactic.Linarith

/-!
# Score envelopes in the original slab, p. 49

Normalize by the cost scale and measure transverse displacement in widths.
The positive envelope is the supremum of the penalized endpoint scores,
truncated below at zero. We use the extended nonnegative reals to represent
the supremum before proving that it is finite almost surely.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace LPP.Directional
open LowerTail Shape Tube

variable (μ : Measure ℝ) [IsProbabilityMeasure μ] (p : ℝ) {m : ℤ}

/-- Score from the origin, including the deterministic displacement penalty. -/
def penalizedScore (hm : 0 < m) (c : ℝ) (y : ℕ) (ω : Site → ℝ) : ℝ :=
  endpointValue ω p (price μ p) hm (Int.natCast_nonneg y) / costScale μ p hm +
    c * |(y:ℝ) - firstMin μ p hm| / width μ p hm

def extendedEnvelope (hm : 0 < m) (c : ℝ) (ω : Site → ℝ) : ℝ≥0∞ :=
  ⨆ y : ℕ, ENNReal.ofReal (penalizedScore μ p hm c y ω)

/-- The variable X on p. 49. On the null set of infinite suprema use zero. -/
def scoreEnvelope (hm : 0 < m) (c : ℝ) (ω : Site → ℝ) : ℝ :=
  (extendedEnvelope μ p hm c ω).toReal

/-- The variable Y on p. 49, the normalized shortfall at the minimizing column. -/
def minLoss (hm : 0 < m) (ω : Site → ℝ) : ℝ :=
  (endpointValue ω p (price μ p) hm (Int.natCast_nonneg (firstMin μ p hm)))⁻ /
    costScale μ p hm

theorem measurable_penalizedScore (hm : 0 < m) (c : ℝ) (y : ℕ) :
    Measurable (penalizedScore μ p hm c y) :=
  ((measurable_rowValue_of_rows (W := id) p (price μ p) _
    (fun v _ _ => measurable_pi_apply v)).div_const _).add measurable_const

theorem measurable_extendedEnvelope (hm : 0 < m) (c : ℝ) :
    Measurable (extendedEnvelope μ p hm c) :=
  Measurable.iSup fun y => (measurable_penalizedScore μ p hm c y).ennreal_ofReal

theorem measurable_scoreEnvelope (hm : 0 < m) (c : ℝ) :
    Measurable (scoreEnvelope μ p hm c) :=
  (measurable_extendedEnvelope μ p hm c).ennreal_toReal

theorem scoreEnvelope_nonneg (hm : 0 < m) (c : ℝ) (ω : Site → ℝ) :
    0 ≤ scoreEnvelope μ p hm c ω := ENNReal.toReal_nonneg

theorem measurable_minLoss (hm : 0 < m) : Measurable (minLoss μ p hm) := by
  have he : Measurable fun ω => endpointValue ω p (price μ p) hm
      (Int.natCast_nonneg (firstMin μ p hm)) :=
    measurable_rowValue_of_rows (W := id) p (price μ p) _ (fun v _ _ => measurable_pi_apply v)
  exact (he.neg.sup measurable_const).div_const _

variable {μ p}

theorem minLoss_nonneg (hμ : ConditionB μ) (hp : (∫ x, x ∂μ) < p)
    (hm : 0 < m) (ω : Site → ℝ) : 0 ≤ minLoss μ p hm ω :=
  div_nonneg (negPart_nonneg _) (costScale_pos hμ hp hm).le

theorem neg_minLoss_le (hμ : ConditionB μ) (hp : (∫ x, x ∂μ) < p)
    (hm : 0 < m) (ω : Site → ℝ) :
    - minLoss μ p hm ω ≤ endpointValue ω p (price μ p) hm
      (Int.natCast_nonneg (firstMin μ p hm)) / costScale μ p hm := by
  rw [minLoss, ← neg_div]
  exact div_le_div_of_nonneg_right (neg_le.mpr le_sup_left) (costScale_pos hμ hp hm).le

/-- The minimizer has absolute first moment at most twice the cost scale,
so the endpoint tail in (3.5) gives a uniform exponential estimate. -/
theorem minLoss_tail (hμ : ConditionB μ) (hp : (∫ x, x ∂μ) < p)
    (hm : 0 < m) (z : ℝ) (hz : 0 ≤ z) :
    (iid μ).real {ω | z < minLoss μ p hm ω} ≤ Real.exp (1/4) * Real.exp (-z/32) := by
  let j := firstMin μ p hm
  let Y (ω : Site → ℝ) := endpointValue ω p (price μ p) hm (Int.natCast_nonneg j)
  have hA := costScale_pos hμ hp hm
  have he : absMean (iid μ) Y ≤ 2 * costScale μ p hm := by
    have h := endpoint_absMean_le hμ hp hm (firstMin μ p hm)
    rw [firstMin_spec hμ hp] at h
    unfold Y j costScale
    linarith only [h,minCost_nonneg hμ hp hm]
  have ht := (endpoint_bounds hμ p (price μ p) hm (Int.natCast_nonneg j)).2 (z/2)
  rw [show -(z/2)/16 = -z/32 by ring] at ht
  refine le_trans (measureReal_mono ?_) ht
  intro ω hω
  have h : z * costScale μ p hm < (Y ω)⁻ := (lt_div_iff₀ hA).mp hω
  rw [negPart_def, lt_sup_iff] at h
  have hv := h.resolve_right (not_lt.mpr (mul_nonneg hz hA.le))
  change Y ω ≤ -(z/2) * absMean (iid μ) Y
  linarith only [hv,mul_le_mul_of_nonneg_left he hz]

end LPP.Directional
