module

public import LPP.LowerTail.Tail
public import LPP.Model.Quantile
import Mathlib.Tactic.Linarith

/-!
# Resampling one vertex in the product environment

Proved. Replacing a single vertex by an independent copy preserves the law.
For a score that changes by the difference of the weights, the triangle
inequality gives a uniform lower bound on its first absolute moment. The
density in condition (B) also rules out atoms of the score.
-/

@[expose] public section

open MeasureTheory Set

namespace LPP.LowerTail

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

/-- Replace the weight at `v` by the last coordinate. -/
def resample (v : Site) (z : (Site → ℝ) × ℝ) : Site → ℝ :=
  Function.update z.1 v z.2

/-- Proved by testing finite cylinders. -/
theorem resample_preserving (μ : Measure ℝ) [IsProbabilityMeasure μ] (v : Site) :
    MeasurePreserving (resample v) ((iid μ).prod μ) (iid μ) := by
  have hm : Measurable (resample v) := by
    apply Measurable.of_eval
    intro w
    by_cases hw : w = v
    · subst w
      simpa [resample] using
        (measurable_snd : Measurable (Prod.snd : (Site → ℝ) × ℝ → ℝ))
    · simp only [resample, Function.update_of_ne hw]
      exact (measurable_pi_apply w).comp measurable_fst
  refine ⟨hm, Measure.eq_infinitePi (fun _ : Site => μ) ?_⟩
  intro s t ht
  rw [Measure.map_apply hm (MeasurableSet.pi s.countable_toSet (fun w _ => ht w))]
  by_cases hv : v ∈ s
  · have he : resample v ⁻¹' (s : Set Site).pi t =
        ((s.erase v : Finset Site) : Set Site).pi t ×ˢ t v := by
      ext z
      simp only [mem_preimage, mem_pi, Finset.mem_coe, mem_prod, Finset.mem_erase]
      constructor
      · intro h
        exact ⟨fun w hw => by simpa [resample, hw.1] using h w hw.2,
          by simpa [resample] using h v hv⟩
      · rintro ⟨h, h'⟩ w hw
        by_cases he : w = v
        · subst w
          simpa [resample] using h'
        · simpa [resample, he] using h w ⟨he, hw⟩
    rw [he, Measure.prod_prod, iid, Measure.infinitePi_pi _ (fun w _ => ht w)]
    exact s.prod_erase_mul (fun w => μ (t w)) hv
  · have he : resample v ⁻¹' (s : Set Site).pi t =
        (s : Set Site).pi t ×ˢ (univ : Set ℝ) := by
      ext z
      simp only [mem_preimage, mem_pi, Finset.mem_coe, mem_prod, mem_univ, and_true]
      apply forall_congr'
      intro w
      apply forall_congr'
      intro hw
      have hne : w ≠ v := by rintro rfl; contradiction
      simp [resample, hne]
    rw [he, Measure.prod_prod, iid, Measure.infinitePi_pi _ (fun w _ => ht w),
      measure_univ, mul_one]

private theorem ae_off_graph (hμ : ConditionB μ) {Y : (Site → ℝ) → ℝ}
    (hy : AEMeasurable Y (iid μ)) :
    ∀ᵐ z ∂(iid μ).prod μ, z.2 ≠ Y z.1 := by
  have := hμ.nullSingleton
  have hf : AEMeasurable (fun z : (Site → ℝ) × ℝ => z.2 - Y z.1) ((iid μ).prod μ) :=
    measurable_snd.aemeasurable.sub
      (hy.comp_quasiMeasurePreserving measurePreserving_fst.quasiMeasurePreserving)
  have hs : NullMeasurableSet {z : (Site → ℝ) × ℝ | z.2 = Y z.1} ((iid μ).prod μ) := by
    simpa only [preimage, mem_singleton_iff, sub_eq_zero] using
      hf.nullMeasurable (measurableSet_singleton (0 : ℝ))
  rw [ae_iff]
  simp only [not_not]
  rw [Measure.prod_apply₀ hs]
  have he (ω : Site → ℝ) : Prod.mk ω ⁻¹' {z : (Site → ℝ) × ℝ | z.2 = Y z.1} = {Y ω} := rfl
  simp [he]

/-- A positive constant that depends only on the one-site law. -/
noncomputable def weightSpread (μ : Measure ℝ) [IsProbabilityMeasure μ] : ℝ :=
  (∫ z, |z.2 - z.1 0| ∂(iid μ).prod μ) / 2

private theorem integrable_diff (hμ : ConditionB μ) :
    Integrable (fun z => |z.2 - z.1 0|) ((iid μ).prod μ) := by
  have hi : Integrable (fun ω : Site → ℝ => ω 0) (iid μ) := by
    apply Integrable.of_bound (measurable_pi_apply _).aestronglyMeasurable 1
    filter_upwards [hμ.ae_weights] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (hω _).1]
    exact (hω _).2
  have h₁ := ((resample_preserving μ 0).integrable_comp hi.aestronglyMeasurable).mpr hi
  have h₂ := ((measurePreserving_fst (ν := μ)).integrable_comp hi.aestronglyMeasurable).mpr hi
  simpa only [Function.comp_def, resample, Function.update_self, Pi.sub_apply] using (h₁.sub h₂).abs

theorem weightSpread_pos (hμ : ConditionB μ) : 0 < weightSpread μ := by
  apply half_pos
  have hnn : 0 ≤ᵐ[(iid μ).prod μ] (fun z => |z.2 - z.1 0|) := .of_forall fun _ => abs_nonneg _
  refine lt_of_le_of_ne (integral_nonneg_of_ae hnn) ?_
  intro he
  have hz := (integral_eq_zero_iff_of_nonneg_ae hnn (integrable_diff hμ)).mp he.symm
  have hn := ae_off_graph hμ (measurable_pi_apply 0).aemeasurable
  obtain ⟨z,hz,hn⟩ := (hz.and hn).exists
  exact hn (sub_eq_zero.mp (abs_eq_zero.mp hz))

variable {X : (Site → ℝ) → ℝ}

/-- The starting weight enters this score with coefficient one. -/
def HasInitialWeight (μ : Measure ℝ) [IsProbabilityMeasure μ] (X : (Site → ℝ) → ℝ) : Prop :=
  ∀ᵐ z ∂(iid μ).prod μ, X (resample 0 z) = X z.1 + (z.2 - z.1 0)

/-- Proved. A score admitting a weight as a common linear summand has no atoms. -/
theorem ae_ne_of_resample (v : Site)
    (hx : ∀ᵐ z ∂(iid μ).prod μ, X (resample v z) = X z.1 + (z.2 - z.1 v))
    (hμ : ConditionB μ) (hi : AEMeasurable X (iid μ)) (a : ℝ) :
    ∀ᵐ ω ∂iid μ, X ω ≠ a := by
  have hr := resample_preserving μ v
  have hs : NullMeasurableSet {ω | X ω = a} (iid μ) :=
    hi.nullMeasurable (measurableSet_singleton _)
  rw [ae_iff]
  simp only [not_not]
  rw [← hr.measure_preimage hs, measure_eq_zero_iff_ae_notMem]
  have hm : AEMeasurable (fun ω => a - X ω + ω v) (iid μ) :=
    (aemeasurable_const.sub hi).add (measurable_pi_apply _).aemeasurable
  filter_upwards [hx, ae_off_graph hμ hm] with z hz hne
  intro he
  change X (resample v z) = a at he
  apply hne
  linarith

/-- Proved. The score has no atom at any fixed level. -/
theorem HasInitialWeight.ae_ne (hx : HasInitialWeight μ X) (hμ : ConditionB μ)
    (hi : Integrable X (iid μ)) (a : ℝ) :
    ∀ᵐ ω ∂iid μ, X ω ≠ a :=
  ae_ne_of_resample 0 hx hμ hi.aemeasurable a

private theorem absMean_comp {f : (Site → ℝ) × ℝ → Site → ℝ}
    (hf : MeasurePreserving f ((iid μ).prod μ) (iid μ)) (hi : Integrable X (iid μ)) :
    (∫ z, |X (f z)| ∂(iid μ).prod μ) = absMean (iid μ) X := by
  have hm : AEStronglyMeasurable (fun ω => |X ω|) (((iid μ).prod μ).map f) := by
    rw [hf.map_eq]
    exact hi.abs.aestronglyMeasurable
  rw [← integral_map hf.measurable.aemeasurable hm, hf.map_eq]
  rfl

/-- Proved. The resampled score and the original score have the same law.
The first absolute moment of their difference is at most twice that of the score. -/
theorem HasInitialWeight.absMean_lower (hx : HasInitialWeight μ X) (hμ : ConditionB μ)
    (hi : Integrable X (iid μ)) : weightSpread μ ≤ absMean (iid μ) X := by
  have hr := resample_preserving μ 0
  have hf := measurePreserving_fst (μ := iid μ) (ν := μ)
  have hi₁ : Integrable (fun z => |X (resample 0 z)|) ((iid μ).prod μ) :=
    (hr.integrable_comp hi.abs.aestronglyMeasurable).mpr hi.abs
  have hi₂ : Integrable (fun z => |X z.1|) ((iid μ).prod μ) :=
    (hf.integrable_comp hi.abs.aestronglyMeasurable).mpr hi.abs
  unfold weightSpread
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2), mul_two]
  calc
    _ ≤ ∫ z, |X (resample 0 z)| + |X z.1| ∂(iid μ).prod μ := by
      apply integral_mono_ae (integrable_diff hμ) (hi₁.add hi₂)
      filter_upwards [hx] with z hz
      change |z.2 - z.1 0| ≤ |X (resample 0 z)| + |X z.1|
      rw [show z.2 - z.1 0 = X (resample 0 z) - X z.1 by linarith]
      exact abs_sub _ _
    _ = _ := by
      rw [integral_add hi₁ hi₂, absMean_comp hr hi, absMean_comp hf hi]

end LPP.LowerTail
