module

public import LPP.Directional.BarrierVariable
public import LPP.Directional.EntranceEnvelope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Distance of the recovering entrance from the minimizing column, p. 49

The free-score envelope and the loss at the minimizing column depend only
on the weights. The simultaneous boundary estimate holds also at the random
recovering entrance. A union bound combines the two estimates.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Real

namespace LPP.Directional
open Stationary LowerTail Shape

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {ν : ProbabilityMeasure State}
  {p p₀ p₁ c C d D t z : ℝ} {m : ℤ} {hm : 0 < m}

private theorem stretched_of_sum {F X Y : State → ℝ} (ht : 0 < t)
    (hc : 0 < c) (hC : 0 < C) (hD : 0 < D)
    (hF : ∀ᵐ s ∂(ν : Measure State), 2 * t * F s ≤ X s + Y s)
    (hX : ∀ u : ℝ, 0 ≤ u → (ν : Measure State).real {s | u < X s} ≤ C * exp (-c * u))
    (hY : ∀ u : ℝ, 0 ≤ u → (ν : Measure State).real {s | u < Y s} ≤ D * exp (-d * √u))
    (hz : 0 ≤ z) :
    (ν : Measure State).real {s | z < F s} ≤
      (C * exp (c * t) + D) * exp (-min (c * t) (d * √t) * √z) := by
  let E := {s | t * z < X s}
  let G := {s | t * z < Y s}
  have ha : (ν : Measure State).real {s | z < F s} ≤ (ν : Measure State).real (E ∪ G) := by
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae
    filter_upwards [hF] with s hs
    intro h
    change z < F s at h
    change t * z < X s ∨ t * z < Y s
    by_contra! hn
    linarith only [hs, hn, mul_lt_mul_of_pos_left h ht]
  have hn := mul_nonneg ht.le hz
  refine ha.trans ((measureReal_union_le _ _).trans
    ((add_le_add (hX _ hn) (hY _ hn)).trans ?_))
  rw [add_mul, mul_assoc C, ← exp_add, Real.sqrt_mul ht.le]
  apply add_le_add
  · refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hC.le
    have he : √z ≤ z + 1 := by
      linarith only [sq_nonneg (√z - 1), Real.sq_sqrt hz, hz]
    linarith only [mul_le_mul_of_nonneg_left he (mul_pos hc ht).le,
      mul_le_mul_of_nonneg_right (min_le_left (c*t) (d*√t)) (sqrt_nonneg z)]
  · refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hD.le
    linarith only [mul_le_mul_of_nonneg_right (min_le_right (c*t) (d*√t)) (sqrt_nonneg z)]

/-- Tail of the sum of the two terms that only involve the weights. -/
theorem ScoreControl.envelope_loss_tail (hs : ScoreControl μ p hm c C)
    (hμ : ConditionB μ) (hp : (∫ x, x ∂μ) < p) (hν : RecoveringLaw (iidLaw μ) ν)
    (hC : 0 < C) (z : ℝ) (hz : 0 ≤ z) :
    (ν : Measure State).real {s | z < scoreEnvelope μ p hm c (weights s) +
      minLoss μ p hm (weights s)} ≤
      (C + exp (1/4)) * exp (-(min c (1/32) / 2) * z) := by
  let X := fun ω => scoreEnvelope μ p hm c ω + minLoss μ p hm ω
  have hx : Measurable X := (measurable_scoreEnvelope ..).add (measurable_minLoss ..)
  change (ν : Measure State).real (weights ⁻¹' {ω | z < X ω}) ≤ _
  rw [(hν.weights_preserving rfl).measureReal_preimage
    (measurableSet_lt measurable_const hx).nullMeasurableSet]
  simpa only [mul_one] using hs.tail_of_le hμ hp hC zero_lt_one
    (F := X) (by simp [X]) z hz

/-- The boundary penalty uses half the displacement penalty in the
score envelope, leaving half to control the distance. -/
theorem ScoreControl.entry_tail (hs : ScoreControl μ p hm c C)
    (hμ : ConditionB μ) (hp : (∫ x, x ∂μ) < p) (hν : RecoveringLaw (iidLaw μ) ν)
    (he : ∀ᵐ s ∂(ν : Measure State), Entrance p (price μ p) hm 0 s)
    (hb : BarrierControl ν p (price μ p) m (firstMin μ p hm) (width μ p hm)
      (costScale μ p hm) (c / 2) d D)
    (hc : 0 < c) (hC : 0 < C) (hD : 0 < D) (z : ℝ) (hz : 0 ≤ z) :
    (ν : Measure State).real {s | z <
      |(entryColumn m 0 s : ℝ) - firstMin μ p hm| / width μ p hm} ≤
      ((C + exp (1/4)) * exp (min c (1/32) / 2 * (c/4)) + D) *
        exp (-min (min c (1/32) / 2 * (c/4)) (d * √(c/4)) * √z) := by
  refine stretched_of_sum (t := c/4) (by positivity) (by positivity) (by positivity) hD
    ?_ (hs.envelope_loss_tail hμ hp hν hC) hb.tail hz
  rw [show 2 * (c / 4) = c - c / 2 by ring]
  apply hs.entry_distance hμ hp hν he
  simpa only [Int.cast_natCast] using hb.dominates

/-- Uniform stretched exponential bound for the normalized displacement
of the recovering entrance in the regime `A ≥ √w`. -/
theorem uniform_entryColumn_tail (hμ : ConditionB μ) (hp₀ : (∫ x, x ∂μ) < p₀)
    (hI : p₀ ≤ p₁) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ p ∈ Icc p₀ p₁, ∀ {ν : ProbabilityMeasure State},
      RecoveringLaw (iidLaw μ) ν → HorizontalMoments ν p (horizontalConstant (p+1)) →
      ∀ {m : ℤ} (hm : 0 < m), √(width μ p hm : ℝ) ≤ costScale μ p hm →
        (∀ᵐ s ∂(ν : Measure State), Entrance p (price μ p) hm 0 s) →
      ∀ z : ℝ, 0 ≤ z → (ν : Measure State).real {s | z <
        |(entryColumn m 0 s : ℝ) - firstMin μ p hm| / width μ p hm} ≤
        C * exp (-c * √z) := by
  obtain ⟨c, C, hc, hC, hs⟩ := uniform_scoreEnvelope hμ hp₀ hI
  obtain ⟨d, D, hd, hD, hb⟩ := uniform_barrierControl p₁ (half_pos hc)
  refine ⟨min (min c (1/32) / 2 * (c/4)) (d * √(c/4)),
    (C + exp (1/4)) * exp (min c (1/32) / 2 * (c/4)) + D, by positivity, by positivity, ?_⟩
  intro p hp ν hν hh m hm ha he
  have hp' := hp₀.trans_le hp.1
  have hw : 0 < width μ p hm := widthAt_pos hμ hp' (hm := hm) le_rfl
  have hd' := hb hν.stationary hh (label_pos hμ hp').le hp.2 (price μ p) m
    (firstMin μ p hm) hw ha
  exact (hs p hp hm).entry_tail hμ hp' hν he hd' hc hC hD

/-- The same tail type for the free column follows from its exponential
bound and the weight marginal of the stationary law. -/
theorem uniform_optColumn_tail (hμ : ConditionB μ) (hp₀ : (∫ x, x ∂μ) < p₀)
    (hI : p₀ ≤ p₁) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ p ∈ Icc p₀ p₁, ∀ {ν : ProbabilityMeasure State},
      RecoveringLaw (iidLaw μ) ν → ∀ {m : ℤ} (hm : 0 < m), ∀ z : ℝ, 1 ≤ z →
      (ν : Measure State).real {s | z <
        |(optColumn p (price μ p) hm 0 s : ℝ) - firstMin μ p hm| / width μ p hm} ≤
        C * exp (-c * √z) := by
  obtain ⟨c, C, hc, hC, ht⟩ := uniform_freeTerminal_tail hμ hp₀ hI
  refine ⟨c, C, hc, hC, ?_⟩
  intro p hp ν hν m hm z hz
  let E := {ω | z <
    |(freeTerminal p (price μ p) hm ω : ℝ) - firstMin μ p hm| / width μ p hm}
  have hJ : Measurable (fun ω => (freeTerminal p (price μ p) hm ω : ℝ)) :=
    (measurable_of_countable fun n : ℕ => (n : ℝ)).comp (measurable_freeTerminal ..)
  have hE : MeasurableSet E := measurableSet_lt measurable_const
    ((continuous_abs.measurable.comp (hJ.sub measurable_const)).div_const _)
  simp only [optColumn_zero, Int.cast_natCast]
  change (ν : Measure State).real (weights ⁻¹' E) ≤ _
  rw [(hν.weights_preserving rfl).measureReal_preimage hE.nullMeasurableSet]
  refine (ht p hp hm z (zero_le_one.trans hz)).trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (mul_le_mul_of_nonpos_left ?_ (neg_nonpos.mpr hc.le))) hC.le)
  exact Real.sqrt_le_iff.mpr ⟨zero_le_one.trans hz, by nlinarith only [hz]⟩

end LPP.Directional
