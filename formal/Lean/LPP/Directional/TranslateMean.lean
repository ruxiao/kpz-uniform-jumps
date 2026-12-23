module

public import LPP.Directional.SeparatedMean
public import LPP.Directional.MaximalHorizontal
public import LPP.Directional.Entrance
public import LPP.Directional.LocationMoment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Translating the comparison with the recovering profile, p. 49

We need only first moments here. Additivity expresses the change of the
entry score through the two horizontal increments at the ends of the slab.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace LPP.Directional
open LowerTail Shape Stationary

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {ν : ProbabilityMeasure State}
    {p p₁ q : ℝ} {m : ℤ}

theorem horizontal_mean (hs : ∀ z, ν.map (shift z) = ν)
    (hh : HorizontalMoments ν p (horizontalConstant (p+1))) (hp : 0 < p) (hp₁ : p ≤ p₁)
    (q : ℝ) (j m : ℤ) (l : ℕ) :
    (∫ s, |centered p q (j,m) (j+l,m) s| ∂(ν : Measure State)) ≤
      256 * horizontalFactor (p₁+1) * Real.sqrt l := by
  have hP : 0 ≤ p+1 := by linarith
  have hc := horizontalFactor_nonneg (show 0 ≤ p₁+1 by linarith)
  refine integral_abs_le_of_eLpNorm_two (measurable_centered ..) (by positivity) ?_
  have h := centeredMax_horizontal hs hh hP q (j,m) (by norm_num : (1:ℝ) ≤ 2) l
  rw [ENNReal.ofReal_ofNat] at h
  refine (eLpNorm_mono (g := centeredMax p q (j,m) (1,0) l)
    (measurable_centered ..).aestronglyMeasurable ?_).trans
    (h.trans (ENNReal.ofReal_le_ofReal ?_))
  · intro s
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (centeredMax_nonneg ..)]
    simpa [Prod.mk_add_mk] using le_centeredMax p q (j,m) (1,0)
      (show |(l : ℤ)| ≤ (l : ℤ) by simp) s
  · have ht : horizontalFactor (p + 1) ≤ horizontalFactor (p₁ + 1) := by
      unfold horizontalFactor
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)

theorem translated_error (hν : RecoveringLaw (iidLaw μ) ν)
    (p q : ℝ) (hm : 0 < m) (j i : ℤ) :
    (∫ s, |optScore p q hm i s - entryScore p q m i (j+i) s| ∂(ν : Measure State)) =
      ∫ s, |optScore p q hm 0 s - entryScore p q m 0 j s| ∂(ν : Measure State) := by
  have hs : MeasurePreserving (shift (i,0)) (ν : Measure State) (ν : Measure State) :=
    ⟨(continuous_shift _).measurable, congrArg ProbabilityMeasure.toMeasure (hν.stationary _)⟩
  have hf := (continuous_abs.measurable.comp
    ((measurable_optScore p q hm 0).sub (measurable_entryScore p q m 0 j))).stronglyMeasurable
  have he := integral_map_of_stronglyMeasurable (μ := (ν : Measure State)) hs.measurable hf
  rw [hs.map_eq] at he
  simpa only [Function.comp_apply, Pi.sub_apply, entryScore_shift, ← optScore_shift] using he.symm

private theorem two_ends {U V F G H K : State → ℝ}
    (hu : Integrable U (ν : Measure State)) (hv : Integrable V (ν : Measure State))
    (hf : Integrable F (ν : Measure State)) (hg : Integrable G (ν : Measure State))
    (hh : Integrable H (ν : Measure State)) (hk : Integrable K (ν : Measure State))
    (he : ∀ s, G s - F s = H s + K s) :
    (∫ s, |U s - V s| ∂(ν : Measure State)) ≤
      (∫ s, |U s - F s| ∂(ν : Measure State)) + (∫ s, |V s - G s| ∂(ν : Measure State)) +
      (∫ s, |H s| ∂(ν : Measure State)) + ∫ s, |K s| ∂(ν : Measure State) := by
  have ha : Integrable (fun s => |U s - F s|) (ν : Measure State) := (hu.sub hf).abs
  have hb : Integrable (fun s => |V s - G s|) (ν : Measure State) := (hv.sub hg).abs
  rw [← integral_add' ha hb, ← integral_add' (ha.add hb) hh.abs,
    ← integral_add' ((ha.add hb).add hh.abs) hk.abs]
  refine integral_mono (hu.sub hv).abs (((ha.add hb).add hh.abs).add hk.abs) ?_
  intro s
  simp only [Pi.add_apply]
  apply abs_le.mpr
  constructor <;> linarith only [he s, le_abs_self (U s - F s), neg_le_abs (U s - F s),
    le_abs_self (V s - G s), neg_le_abs (V s - G s), le_abs_self (H s), neg_le_abs (H s),
    le_abs_self (K s), neg_le_abs (K s)]

theorem translated_mean (hμ : ConditionB μ) (hp : (∫ t, t ∂μ) < p) (hp₁ : p ≤ p₁)
    (hν : RecoveringLaw (iidLaw μ) ν)
    (hh : HorizontalMoments ν p (horizontalConstant (p+1)))
    (hi : ∀ v, Integrable (fromZero v) (ν : Measure State))
    (hm : 0 < m) (j : ℤ) (l : ℕ) :
    (∫ s, |optScore p (price μ p) hm 0 s - optScore p (price μ p) hm l s| ∂(ν : Measure State)) ≤
      2 * (∫ s, |optScore p (price μ p) hm 0 s - entryScore p (price μ p) m 0 j s|
        ∂(ν : Measure State)) + 512 * horizontalFactor (p₁+1) * Real.sqrt l := by
  let q := price μ p
  have hf : ∀ i k : ℤ, Integrable (entryScore p q m i k) (ν : Measure State) :=
    fun _ _ => integrable_centered hi _ _ _ _
  have hb := two_ends (integrable_optScore hμ hp hν hm 0)
    (integrable_optScore hμ hp hν hm l) (hf 0 j) (hf l (j+l))
    (integrable_centered hi p q (l,0) (0,0)) (integrable_centered hi p q (j,m) (j+l,m))
    (entryScore_sub p q m l j)
  rw [translated_error hν p q hm j l] at hb
  have hu := horizontal_mean hν.stationary hh (label_pos hμ hp) hp₁ q
  have hx := hu 0 0 l
  rw [zero_add] at hx
  simp_rw [centered_swap p q _ (0,0) (↑l,0), abs_neg] at hb
  exact hb.trans (by unfold q at *; linarith only [hx, hu j m l])

end LPP.Directional
