module

public import LPP.Directional.EnvelopeUpper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Free score and optimal terminal, p. 49

The score at the minimizing column bounds the free score from below.
The same upper envelope controls the score at the random optimal column.
Combining the bounds costs only a union bound, without independence.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace LPP.Directional
open Shape LowerTail

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p p₀ p₁ c C : ℝ} {m : ℤ} {hm : 0 < m}

/-- Evaluate the simultaneous upper envelope at the maximizing terminal. -/
theorem ScoreControl.free_bounds (hs : ScoreControl μ p hm c C)
    (hμ : ConditionB μ) (hp : (∫ x, x ∂μ) < p) :
    ∀ᵐ ω ∂iid μ,
      -minLoss μ p hm ω ≤ freeScore p (price μ p) hm ω / costScale μ p hm ∧
      freeScore p (price μ p) hm ω / costScale μ p hm ≤ scoreEnvelope μ p hm c ω -
        c * |(freeTerminal p (price μ p) hm ω:ℝ) - firstMin μ p hm| / width μ p hm := by
  filter_upwards [hs.dominates, (freeScore_spec hμ hp hm).1, freeTerminal_score hμ hp hm]
    with ω he hu hj
  refine ⟨(neg_minLoss_le hμ hp hm ω).trans (div_le_div_of_nonneg_right
    ((free_le_iff hu _).mp le_rfl _) (costScale_pos hμ hp hm).le), ?_⟩
  rw [hj]
  exact he _

/-- Exponential control of anything bounded by a multiple of the sum of
the upper envelope and minimizing-column loss. -/
theorem ScoreControl.tail_of_le (hs : ScoreControl μ p hm c C)
    (hμ : ConditionB μ) (hp : (∫ x, x ∂μ) < p) (hC : 0 < C)
    {d : ℝ} (hd : 0 < d) {F : (Site → ℝ) → ℝ}
    (hF : ∀ᵐ ω ∂iid μ, d * F ω ≤ scoreEnvelope μ p hm c ω + minLoss μ p hm ω)
    (z : ℝ) (hz : 0 ≤ z) :
    (iid μ).real {ω | z < F ω} ≤
      (C + Real.exp (1/4)) * Real.exp (-(min c (1/32)*d/2)*z) := by
  let t := d*z/2
  have ht : 0 ≤ t := by unfold t; positivity
  let E := {ω | t < scoreEnvelope μ p hm c ω}
  let G := {ω | t < minLoss μ p hm ω}
  have ha : (iid μ).real {ω | z < F ω} ≤ (iid μ).real (E ∪ G) := by
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae
    filter_upwards [hF] with ω hω
    intro h
    change z < F ω at h
    change t < scoreEnvelope μ p hm c ω ∨ t < minLoss μ p hm ω
    unfold t
    by_contra! hn
    linarith only [hω,hn,mul_lt_mul_of_pos_left h hd]
  refine ha.trans ((measureReal_union_le _ _).trans
    ((add_le_add (hs.tail t ht) (minLoss_tail hμ hp hm t ht)).trans ?_))
  rw [add_mul,show -(min c (1/32)*d/2)*z = -(min c (1/32))*t by unfold t; ring]
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) ht)) hC.le
  · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
    linarith only [mul_le_mul_of_nonneg_right (min_le_right c (1/32)) ht]

theorem ScoreControl.terminal_tail (hs : ScoreControl μ p hm c C)
    (hμ : ConditionB μ) (hp : (∫ x, x ∂μ) < p) (hc : 0 < c) (hC : 0 < C)
    (z : ℝ) (hz : 0 ≤ z) :
    (iid μ).real {ω | z <
      |(freeTerminal p (price μ p) hm ω:ℝ) - firstMin μ p hm| / width μ p hm} ≤
      (C + Real.exp (1/4)) * Real.exp (-(min c (1/32)*c/2)*z) := by
  refine hs.tail_of_le hμ hp hC hc ?_ z hz
  filter_upwards [hs.free_bounds hμ hp] with ω h
  rw [← mul_div_assoc]
  linarith only [h.1,h.2]

theorem ScoreControl.freeScore_tail (hs : ScoreControl μ p hm c C)
    (hμ : ConditionB μ) (hp : (∫ x, x ∂μ) < p) (hc : 0 < c) (hC : 0 < C)
    (z : ℝ) (hz : 0 ≤ z) :
    (iid μ).real {ω | z < |freeScore p (price μ p) hm ω| / costScale μ p hm} ≤
      (C + Real.exp (1/4)) * Real.exp (-(min c (1/32)/2)*z) := by
  rw [← mul_one (min c (1/32))]
  refine hs.tail_of_le hμ hp hC zero_lt_one ?_ z hz
  filter_upwards [hs.free_bounds hμ hp] with ω h
  rw [one_mul, ← abs_of_pos (costScale_pos hμ hp hm), ← abs_div, abs_le]
  constructor
  · linarith only [h.1,scoreEnvelope_nonneg μ p hm c ω]
  · have ht : 0 ≤ c * |(freeTerminal p (price μ p) hm ω:ℝ) - firstMin μ p hm| /
        width μ p hm := by positivity
    linarith only [h.2,ht,minLoss_nonneg hμ hp hm ω]

/-- Uniform control of the normalized displacement of the free optimum. -/
theorem uniform_freeTerminal_tail (hμ : ConditionB μ) (hp₀ : (∫ x, x ∂μ) < p₀)
    (hI : p₀ ≤ p₁) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ p ∈ Icc p₀ p₁, ∀ {m : ℤ} (hm : 0 < m),
      ∀ z : ℝ, 0 ≤ z →
        (iid μ).real {ω | z <
          |(freeTerminal p (price μ p) hm ω:ℝ) - firstMin μ p hm| / width μ p hm} ≤
          C * Real.exp (-c*z) := by
  obtain ⟨c,C,hc,hC,h⟩ := uniform_scoreEnvelope hμ hp₀ hI
  exact ⟨min c (1/32)*c/2, C + Real.exp (1/4), by positivity, by positivity,
    fun p hp _ hm => (h p hp hm).terminal_tail hμ (hp₀.trans_le hp.1) hc hC⟩

/-- Uniform control of both tails of the normalized free maximum. -/
theorem uniform_freeScore_tail (hμ : ConditionB μ) (hp₀ : (∫ x, x ∂μ) < p₀)
    (hI : p₀ ≤ p₁) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ p ∈ Icc p₀ p₁, ∀ {m : ℤ} (hm : 0 < m),
      ∀ z : ℝ, 0 ≤ z →
        (iid μ).real {ω | z <
          |freeScore p (price μ p) hm ω| / costScale μ p hm} ≤
          C * Real.exp (-c*z) := by
  obtain ⟨c,C,hc,hC,h⟩ := uniform_scoreEnvelope hμ hp₀ hI
  exact ⟨min c (1/32)/2, C + Real.exp (1/4), by positivity, by positivity,
    fun p hp _ hm => (h p hp hm).freeScore_tail hμ (hp₀.trans_le hp.1) hc hC⟩

end LPP.Directional
