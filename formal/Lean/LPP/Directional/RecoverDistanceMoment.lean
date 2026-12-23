module

public import LPP.Directional.RecoverDistance
public import LPP.Directional.LocationMax
import Mathlib.Tactic.Linarith

/-!
# L² comparison of the free and recovering scores, p. 49

Both random columns satisfy stretched exponential bounds. The two
boundary increments at these columns consequently have second moments
of order at most the width. The sandwich in (4.4) transfers this estimate
to the difference of the scores, without requiring any independence.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Real
open scoped ENNReal

namespace LPP.Directional
open Stationary LowerTail Shape

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {ν : ProbabilityMeasure State}
  {p p₀ p₁ q P c C d D : ℝ} {m j : ℤ} {hm : 0 < m} {w : ℕ}

/-- A direct consequence of the boundary comparison, for an arbitrary
reference column and any common scale for the two distances. -/
theorem optScore_entryScore_L2 (hs : ∀ z, ν.map (shift z) = ν)
    (hh : HorizontalMoments ν p (horizontalConstant P)) (hP : 0 ≤ P)
    (he : ∀ᵐ s ∂(ν : Measure State), Entrance p q hm 0 s)
    (hw : 0 < w) (hc : 0 < c) (hC : 0 ≤ C) (hd : 0 < d) (hD : 0 ≤ D)
    (hJ : ∀ z : ℝ, 1 ≤ z → (ν : Measure State).real
      {s | z < |(optColumn p q hm 0 s : ℝ) - j| / w} ≤ C * exp (-c * √z))
    (hK : ∀ z : ℝ, 1 ≤ z → (ν : Measure State).real
      {s | z < |(entryColumn m 0 s : ℝ) - j| / w} ≤ D * exp (-d * √z)) :
    eLpNorm (fun s => optScore p q hm 0 s - entryScore p q m 0 j s) 2 (ν : Measure State) ≤
      ENNReal.ofReal ((locationConstant P c C + locationConstant P d D) * √(w : ℝ)) := by
  let f := fun s => boundaryScore p q m j (optColumn p q hm 0 s) s
  let g := fun s => boundaryScore p q m j (entryColumn m 0 s) s
  have hf : Measurable f := measurable_boundaryScore_comp _ _ _ _ (measurable_optColumn ..)
  have hg : Measurable g := measurable_boundaryScore_comp _ _ _ _ (measurable_entryColumn ..)
  have hb : eLpNorm ((fun s => ‖f s‖) + (fun s => ‖g s‖)) 2 (ν : Measure State) ≤
      ENNReal.ofReal ((locationConstant P c C + locationConstant P d D) * √(w : ℝ)) := by
    refine (eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans ?_
    rw [eLpNorm_norm f hf.aestronglyMeasurable, eLpNorm_norm g hg.aestronglyMeasurable,
      add_mul, ENNReal.ofReal_add (mul_nonneg (locationConstant_nonneg ..) (sqrt_nonneg _))
        (mul_nonneg (locationConstant_nonneg ..) (sqrt_nonneg _))]
    exact add_le_add (boundaryScore_L2 hs hh hP q m j hw hc hC (measurable_optColumn ..) hJ)
      (boundaryScore_L2 hs hh hP q m j hw hd hD (measurable_entryColumn ..) hK)
  have hF : Measurable (fun s => optScore p q hm 0 s - entryScore p q m 0 j s) :=
    (measurable_optScore ..).sub (measurable_entryScore ..)
  refine (eLpNorm_mono_ae_real hF.aestronglyMeasurable ?_).trans hb
  filter_upwards [he] with s h
  simp only [Pi.add_apply, Real.norm_eq_abs]
  exact (h.abs_difference_le j).trans
    (max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _)))

/-- The uniform L² comparison on a compact interval of labels. -/
theorem uniform_optScore_entryScore_L2 (hμ : ConditionB μ) (hp₀ : (∫ x, x ∂μ) < p₀)
    (hI : p₀ ≤ p₁) :
    ∃ C : ℝ, 0 < C ∧ ∀ p ∈ Icc p₀ p₁, ∀ {ν : ProbabilityMeasure State},
      RecoveringLaw (iidLaw μ) ν → HorizontalMoments ν p (horizontalConstant (p+1)) →
      ∀ {m : ℤ} (hm : 0 < m), √(width μ p hm : ℝ) ≤ costScale μ p hm →
        (∀ᵐ s ∂(ν : Measure State), Entrance p (price μ p) hm 0 s) →
      eLpNorm (fun s => optScore p (price μ p) hm 0 s -
        entryScore p (price μ p) m 0 (firstMin μ p hm) s) 2 (ν : Measure State) ≤
        ENNReal.ofReal (C * √(width μ p hm : ℝ)) := by
  obtain ⟨c, C, hc, hC, hJ⟩ := uniform_optColumn_tail hμ hp₀ hI
  obtain ⟨d, D, hd, hD, hK⟩ := uniform_entryColumn_tail hμ hp₀ hI
  let P := p₁ + 1
  let L := locationConstant P c C + locationConstant P d D
  refine ⟨max 1 L, zero_lt_one.trans_le (le_max_left ..), ?_⟩
  intro p hp ν hν hh m hm ha he
  have hP : 0 ≤ P := by unfold P; linarith [(label_pos hμ hp₀).trans_le hI]
  have hh' := horizontalMoments_mono hh (show p + 1 ≤ P from add_le_add hp.2 le_rfl)
  have hw : 0 < width μ p hm := widthAt_pos hμ (hp₀.trans_le hp.1) (hm := hm) le_rfl
  have hj (z : ℝ) (hz : 1 ≤ z) := hJ p hp hν hm z hz
  have hk (z : ℝ) (hz : 1 ≤ z) := hK p hp hν hh hm ha he z (zero_le_one.trans hz)
  refine (optScore_entryScore_L2 (j := (firstMin μ p hm : ℤ))
    hν.stationary hh' hP he hw hc hC.le hd hD.le ?_ ?_).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right 1 L) (sqrt_nonneg _)))
  · simpa only [Int.cast_natCast] using hj
  · simpa only [Int.cast_natCast] using hk

/-- The first absolute moment has the same uniform bound. -/
theorem uniform_optScore_entryScore (hμ : ConditionB μ) (hp₀ : (∫ x, x ∂μ) < p₀)
    (hI : p₀ ≤ p₁) :
    ∃ C : ℝ, 0 < C ∧ ∀ p ∈ Icc p₀ p₁, ∀ {ν : ProbabilityMeasure State},
      RecoveringLaw (iidLaw μ) ν → HorizontalMoments ν p (horizontalConstant (p+1)) →
      ∀ {m : ℤ} (hm : 0 < m), √(width μ p hm : ℝ) ≤ costScale μ p hm →
        (∀ᵐ s ∂(ν : Measure State), Entrance p (price μ p) hm 0 s) →
      (∫ s, |optScore p (price μ p) hm 0 s -
        entryScore p (price μ p) m 0 (firstMin μ p hm) s| ∂(ν : Measure State)) ≤
        C * √(width μ p hm : ℝ) := by
  obtain ⟨C, hC, h⟩ := uniform_optScore_entryScore_L2 hμ hp₀ hI
  refine ⟨C, hC, ?_⟩
  intro p hp ν hν hh m hm ha he
  exact integral_abs_le_of_eLpNorm_two ((measurable_optScore ..).sub (measurable_entryScore ..))
    (mul_nonneg hC.le (sqrt_nonneg _)) (h p hp hν hh hm ha he)

/-- Since the recovering score is centered, the same comparison controls
the absolute mean of the free optimum. -/
theorem abs_integral_optScore_le (hμ : ConditionB μ) (hp : (∫ x, x ∂μ) < p)
    (hν : RecoveringLaw (iidLaw μ) ν)
    (hi : ∀ v, Integrable (fromZero v) (ν : Measure State))
    (he : ∀ x y : Site, (∫ s, increment s x y ∂(ν : Measure State)) =
      p * (y - x).1 + price μ p * (y - x).2) (hm : 0 < m) (j : ℤ) :
    |∫ s, optScore p (price μ p) hm 0 s ∂(ν : Measure State)| ≤
      ∫ s, |optScore p (price μ p) hm 0 s - entryScore p (price μ p) m 0 j s|
        ∂(ν : Measure State) := by
  have hf : Integrable (entryScore p (price μ p) m 0 j) (ν : Measure State) :=
    integrable_centered hi _ _ _ _
  refine le_trans ?_ abs_integral_le_integral_abs
  rw [integral_sub (integrable_optScore hμ hp hν hm 0) hf, integral_entryScore hi he, sub_zero]

end LPP.Directional
