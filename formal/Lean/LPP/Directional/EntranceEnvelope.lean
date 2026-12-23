module

public import LPP.Directional.Entrance
public import LPP.Directional.Envelope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Evaluating the score envelope at the recovering entrance, p. 49

The entry may depend on all the weights and on the boundary profile.
The bound at that entry follows from the simultaneous endpoint estimate.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace LPP.Directional

open Stationary LowerTail Shape

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {ν : ProbabilityMeasure State}
  {m : ℤ} {hm : 0 < m} {p c C ε : ℝ}

/-- The bounds for F₀ using the minimizing endpoint below and the
recovering entrance K₀ above. -/
theorem ScoreControl.entry_bounds (hs : ScoreControl μ p hm c C)
    (hμ : ConditionB μ) (hp : (∫ t, t ∂μ) < p) (hν : RecoveringLaw (iidLaw μ) ν)
    (he : ∀ᵐ s ∂(ν : Measure State), Entrance p (price μ p) hm 0 s) :
    ∀ᵐ s ∂(ν : Measure State),
      -minLoss μ p hm (weights s) ≤
        entryScore p (price μ p) m 0 (firstMin μ p hm) s / costScale μ p hm ∧
      entryScore p (price μ p) m 0 (firstMin μ p hm) s / costScale μ p hm ≤
        scoreEnvelope μ p hm c (weights s) -
          c * |(entryColumn m 0 s : ℝ) - firstMin μ p hm| / width μ p hm +
          boundaryScore p (price μ p) m (firstMin μ p hm) (entryColumn m 0 s) s /
            costScale μ p hm := by
  filter_upwards [he, (hν.weights_preserving rfl).quasiMeasurePreserving.ae hs.dominates]
    with s h hdom
  constructor
  · exact (neg_minLoss_le hμ hp hm _).trans (div_le_div_of_nonneg_right
      (h.lower (Int.natCast_nonneg _)).1 (costScale_pos hμ hp hm).le)
  · rw [h.entry_eq, add_div]
    refine add_le_add ?_ le_rfl
    have hK : 0 ≤ entryColumn m 0 s := entryColumn_ge m 0 s
    have hd := hdom (entryColumn m 0 s).toNat
    rw [← Int.cast_natCast (R := ℝ) (entryColumn m 0 s).toNat] at hd
    simpa only [Int.toNat_of_nonneg hK] using hd

/-- Any simultaneous horizontal envelope Y with slope ε controls the distance
of the recovering entrance from the minimizing displacement. -/
theorem ScoreControl.entry_distance (hs : ScoreControl μ p hm c C)
    (hμ : ConditionB μ) (hp : (∫ t, t ∂μ) < p) (hν : RecoveringLaw (iidLaw μ) ν)
    (he : ∀ᵐ s ∂(ν : Measure State), Entrance p (price μ p) hm 0 s)
    {Y : State → ℝ}
    (hY : ∀ᵐ s ∂(ν : Measure State), ∀ y : ℤ,
      |boundaryScore p (price μ p) m (firstMin μ p hm) y s| / costScale μ p hm -
        ε * |(y : ℝ) - firstMin μ p hm| / width μ p hm ≤ Y s) :
    ∀ᵐ s ∂(ν : Measure State), (c-ε) *
      (|(entryColumn m 0 s : ℝ) - firstMin μ p hm| / width μ p hm) ≤
        scoreEnvelope μ p hm c (weights s) + minLoss μ p hm (weights s) + Y s := by
  filter_upwards [hs.entry_bounds hμ hp hν he, hY] with s h hs'
  have hu := div_le_div_of_nonneg_right
    (le_abs_self (boundaryScore p (price μ p) m (firstMin μ p hm) (entryColumn m 0 s) s))
    (costScale_pos hμ hp hm).le
  rw [← mul_div_assoc, sub_mul, sub_div]
  linarith only [h.1, h.2, hu, hs' (entryColumn m 0 s)]

end LPP.Directional
