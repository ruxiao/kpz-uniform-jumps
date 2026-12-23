module

public import LPP.Directional.ReflectBasic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# From axis bounds to directional maximal bounds, p. 52

The diagonal increment is the difference of a horizontal increment from
zero and a vertical increment from the diagonal endpoint. Stationarity
moves this second increment to the origin before the maximal estimate.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace LPP.Directional
open Stationary Shape

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p q P r : ℝ} {u : Site}
  {ν ν' : ProbabilityMeasure State} {n : ℕ}

private theorem horizontal_single (hh : HorizontalMoments ν p (horizontalConstant P))
    (hP : 0 ≤ P) (q : ℝ) (hr : 1 ≤ r) (hn : 0 < n) :
    eLpNorm (centered p q 0 (n • (1, 0))) (ENNReal.ofReal r) (ν : Measure State) ≤
      ENNReal.ofReal (horizontalFactor P * r * Real.sqrt n) := by
  have he : centered p q 0 (n • (1, 0)) =
      (fun s => increment s 0 (n • (1, 0)) - n * p) := by
    funext s
    simp [centered, mul_comm p]
  rw [he]
  exact (hh r hr n hn).trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (horizontalConstant_le hP hr) (Real.sqrt_nonneg n)))

theorem vertical_single (hμ : ConditionB μ) (hp : (∫ t, t ∂μ) < p)
    (hν : RecoveringLaw (iidLaw μ) ν) (hν' : RecoveringLaw (iidLaw μ) ν')
    (h : HasContactLimits μ p ν) (h' : HasContactLimits μ (price μ p) ν')
    (hh' : HorizontalMoments ν' (price μ p) (horizontalConstant P))
    (hP : 0 ≤ P) (hr : 1 ≤ r) (hn : 0 < n) :
    eLpNorm (centered p (price μ p) 0 (n • (0, 1))) (ENNReal.ofReal r)
      (ν : Measure State) ≤ ENNReal.ofReal (horizontalFactor P * r * Real.sqrt n) := by
  rw [centered_reflect hμ hp hν hν' h h']
  exact horizontal_single hh' hP p hr hn

theorem diagonal_single (hs : ∀ z, ν.map (shift z) = ν) (p q : ℝ)
    (hr : 1 ≤ r) (n : ℕ) :
    eLpNorm (centered p q 0 (n • (1,-1))) (ENNReal.ofReal r) (ν : Measure State) ≤
      eLpNorm (centered p q 0 (n • (1,0))) (ENNReal.ofReal r) (ν : Measure State) +
      eLpNorm (centered p q 0 (n • (0,1))) (ENNReal.ofReal r) (ν : Measure State) := by
  let a : Site := n • (1,0)
  let b : Site := n • (1,-1)
  have hb : n • ((0,1) : Site) + b = a := by
    simp [a, b]
  have he : centered p q 0 b =
      centered p q 0 a - centered p q 0 (n • (0,1)) ∘ shift b := by
    funext s
    simp only [Pi.sub_apply, Function.comp_apply, centered_shift, zero_add, hb]
    exact (eq_sub_iff_add_eq).mpr (centered_add p q s 0 b a)
  have hm : MeasurePreserving (shift b) (ν : Measure State) (ν : Measure State) :=
    ⟨(continuous_shift _).measurable, congrArg ProbabilityMeasure.toMeasure (hs _)⟩
  change eLpNorm (centered p q 0 b) _ _ ≤ _
  rw [he]
  refine (eLpNorm_sub_le (by simpa using ENNReal.ofReal_le_ofReal hr :
    1 ≤ ENNReal.ofReal r)).trans ?_
  rw [eLpNorm_comp_measurePreserving (measurable_centered ..).aestronglyMeasurable hm]

/-- All three directions of (4.3) at a fixed label. The same law is used
for all directions, lengths, moments and initial sites. -/
theorem reflected_maximal (hμ : ConditionB μ) (hp : (∫ t, t ∂μ) < p)
    (hν : RecoveringLaw (iidLaw μ) ν) (hν' : RecoveringLaw (iidLaw μ) ν')
    (h : HasContactLimits μ p ν) (h' : HasContactLimits μ (price μ p) ν')
    (hh : HorizontalMoments ν p (horizontalConstant P))
    (hh' : HorizontalMoments ν' (price μ p) (horizontalConstant P))
    (hP : 0 ≤ P) (x : Site) (hu : u = (1,0) ∨ u = (0,1) ∨ u = (1,-1))
    (hr : 1 ≤ r) (k : ℕ) :
    eLpNorm (centeredMax p (price μ p) x u k) (ENNReal.ofReal r) (ν : Measure State) ≤
      ENNReal.ofReal (128 * (2 * horizontalFactor P) * r * Real.sqrt k) := by
  have hF := horizontalFactor_nonneg hP
  refine centeredMax_bound hν.stationary (by positivity : 0 ≤ 2 * horizontalFactor P)
    ?_ x hr k
  intro t ht n hn
  have ht' := zero_lt_one.trans_le ht
  have hb : 0 ≤ horizontalFactor P * t * Real.sqrt n := by positivity
  have ha := horizontal_single hh hP (price μ p) ht hn
  have hv := vertical_single hμ hp hν hν' h h' hh' hP ht hn
  rw [show 2 * horizontalFactor P * t * Real.sqrt n =
    horizontalFactor P * t * Real.sqrt n + horizontalFactor P * t * Real.sqrt n by ring,
    ENNReal.ofReal_add hb hb]
  rcases hu with rfl | rfl | rfl
  · exact ha.trans le_self_add
  · exact hv.trans le_self_add
  · exact (diagonal_single hν.stationary p (price μ p) ht n).trans (add_le_add ha hv)

end LPP.Directional
