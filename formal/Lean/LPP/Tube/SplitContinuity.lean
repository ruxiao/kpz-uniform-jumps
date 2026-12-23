module

public import LPP.Tube.Split
import LPP.Model.Quantile
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The distribution of the maximum in a finite tube, p. 45

Almost surely no piece has a prescribed score. For a finite family, each
sample therefore gives locally constant success indicators near a fixed
threshold and eventually vanishing indicators as the threshold grows.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Topology

namespace LPP.Tube

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {A : Set Piece} {p q : ℝ}

private theorem tendsto_above {l : Filter ℝ} [l.IsCountablyGenerated]
    {E : Set (Site → ℝ)} (hE : MeasurableSet E)
    (h : ∀ᵐ ω ∂iid μ, ∀ᶠ t in l, ω ∈ above A p q t ↔ ω ∈ E) :
    Tendsto (fun t => (iid μ).real (above A p q t)) l (𝓝 ((iid μ).real E)) := by
  simp_rw [← integral_indicator_one (measurableSet_above A p q _), ← integral_indicator_one hE]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    (Eventually.of_forall fun t => (measurable_const.indicator
      (measurableSet_above A p q t)).aestronglyMeasurable) ?_ (integrable_const _) ?_
  · refine Eventually.of_forall fun t => ae_of_all _ fun ω => ?_
    by_cases ht : ω ∈ above A p q t <;> simp [ht]
  filter_upwards [h] with ω hω
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hω] with t ht
  by_cases he : ω ∈ E <;> simp [ht, he]

/-- Almost surely no candidate has a score equal to this threshold.
The family may be infinite. -/
theorem ae_piece_ne (hμ : ConditionB μ) (p q z : ℝ) :
    ∀ᵐ ω ∂iid μ, ∀ a : Piece, a.score ω p q ≠ z := by
  have := hμ.nullSingleton
  exact ae_all_iff.mpr fun a => (a.test p q z).ae_ne μ

theorem continuous_above (hμ : ConditionB μ) (hA : A.Finite) (p q : ℝ) :
    Continuous (fun t => (iid μ).real (above A p q t)) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  refine tendsto_above (measurableSet_above A p q z) ?_
  filter_upwards [ae_piece_ne hμ p q z] with ω hω
  have he : ∀ᶠ t in 𝓝 z, ∀ a ∈ A, t < a.score ω p q ↔ z < a.score ω p q := by
    refine hA.eventually_all.mpr fun a _ => ?_
    rcases (hω a).lt_or_gt with ha | ha
    · filter_upwards [lt_mem_nhds ha] with t ht
      exact iff_of_false (not_lt.mpr ht.le) (not_lt.mpr ha.le)
    · filter_upwards [gt_mem_nhds ha] with t ht
      exact iff_of_true ht ha
  filter_upwards [he] with t ht
  exact ⟨fun ⟨a, ha, hgt⟩ => ⟨a, ha, (ht a ha).mp hgt⟩,
    fun ⟨a, ha, hgt⟩ => ⟨a, ha, (ht a ha).mpr hgt⟩⟩

theorem tendsto_above_atTop_of_finite (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hA : A.Finite) (p q : ℝ) :
    Tendsto (fun t => (iid μ).real (above A p q t)) atTop (𝓝 0) := by
  rw [← measureReal_empty (μ := iid μ)]
  refine tendsto_above MeasurableSet.empty (ae_of_all _ fun ω => ?_)
  have he : ∀ᶠ t : ℝ in atTop, ∀ a ∈ A, a.score ω p q ≤ t :=
    hA.eventually_all.mpr fun a _ => eventually_ge_atTop _
  filter_upwards [he] with t ht
  exact iff_of_false (fun ⟨a, ha, hgt⟩ => hgt.not_ge (ht a ha)) (notMem_empty _)

/-- Specialization to the same hypotheses as `continuous_above`. -/
theorem tendsto_above_atTop (_hμ : ConditionB μ) (hA : A.Finite) (p q : ℝ) :
    Tendsto (fun t => (iid μ).real (above A p q t)) atTop (𝓝 0) :=
  tendsto_above_atTop_of_finite μ hA p q

end LPP.Tube
