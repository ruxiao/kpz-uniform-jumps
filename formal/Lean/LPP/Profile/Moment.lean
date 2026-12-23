module

public import LPP.Profile.MomentField
public import LPP.Profile.MomentPower
public import LPP.Profile.MomentVariance
import Mathlib.Tactic.Ring

/-!
# The horizontal Busemann variance is the variance of the pinned row, p. 52

In the reversed coordinates the centered increment from `0` to `(m,-m)`
is `-Z(-m)`. Taking the variance removes the first sign, and stationarity
removes the second.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory

namespace LPP.Profile
open Stationary Directional Shape Landscape

theorem increment_eq_const_sub_Z (d : ℝ) (i : ℤ) (s : State) :
    increment s 0 (i, -i) = d * i - Z d (-i) s := by
  have he : -(site (-i) 0) = (i, -i) := by simp [site]
  rw [Z, pinned_layer_zero, H, he, Int.cast_neg, increment, increment]
  ring

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {ν : ProbabilityMeasure State}
  {p C : ℝ} {B : BusemannField}

theorem horizontalVariance_eq_V (hν : RecoveringLaw (iidLaw μ) ν) (hrp : Represents μ p ν B)
    (hmax : MaxBound μ p ν C) (m : ℕ) :
    horizontalVariance μ B m = V ν (Shape.slope μ p) m := by
  let d := Shape.slope μ p
  rw [horizontalVariance, (identDistrib_B_increment hν hrp 0 (m, -(m : ℤ))).variance_eq]
  have he : (fun s => increment s 0 (m, -(m : ℤ))) =
      (fun s => d * (m : ℤ) - Z d (-(m : ℤ)) s) := by
    funext s
    exact increment_eq_const_sub_Z d m s
  rw [he, variance_const_sub (measurable_Z ..).aestronglyMeasurable,
    variance_Z hmax hν, V_neg hν]

theorem horizontalVariance_le (hν : RecoveringLaw (iidLaw μ) ν) (hrp : Represents μ p ν B)
    (hmax : MaxBound μ p ν C) (m : ℕ) :
    horizontalVariance μ B m ≤ 4 * C ^ 2 * m := by
  rw [horizontalVariance_eq_V hν hrp hmax]
  simpa using V_le hmax m

end LPP.Profile
