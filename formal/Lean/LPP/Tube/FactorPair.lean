module

public import LPP.Tube.FactorBasic

/-!
# Two-factor expectation inequality, p. 47

For each environment take the union of the open rectangles attached to
admissible pairs of factors. Its area dominates every admissible product.
At fixed thresholds the horizontal section is a disjoint occurrence of
two path tests. Tonelli and Lemma 3.4 then bound the mean by a product.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set LPP.Disjoint
open scoped ENNReal

namespace LPP.Tube.FactorFamily

private def strip (u : ℝ≥0∞) : Set ℝ := {x | 0 < x ∧ ENNReal.ofReal x < u}

private theorem volume_strip (u : ℝ≥0∞) : volume (strip u) = u := by
  by_cases h : u = ∞
  · subst u
    have he : strip ∞ = Ioi 0 := by ext; simp [strip]
    rw [he, Real.volume_Ioi]
  · have he : strip u = Ioo 0 u.toReal := by
      ext x
      refine and_congr_right fun hx => ?_
      rw [← ENNReal.ofReal_lt_ofReal_iff_of_nonneg hx.le, ENNReal.ofReal_toReal h]
    rw [he, Real.volume_Ioo, sub_zero, ENNReal.ofReal_toReal h]

private def below (A : FactorFamily) : Set ((Site → ℝ) × ℝ) :=
  {z | z.2 ∈ strip (A.peak z.1)}

private theorem measurableSet_below (A : FactorFamily) : MeasurableSet A.below :=
  (measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_lt measurable_snd.ennreal_ofReal (A.measurable_peak.comp measurable_fst))

private theorem cut_eq (A : FactorFamily) (x : ℝ) :
    (A.cut x).event = (fun ω => (ω,x)) ⁻¹' A.below :=
  Set.ext fun ω => A.mem_cut x ω

variable (μ : Measure ℝ) [IsProbabilityMeasure μ]

theorem measurable_cut_mass (A : FactorFamily) :
    Measurable fun x => iid μ (A.cut x).event := by
  simp_rw [cut_eq]
  exact measurable_measure_prodMk_right A.measurableSet_below

theorem mean_eq_lintegral_cut (A : FactorFamily) :
    A.mean μ = ∫⁻ x : ℝ, iid μ (A.cut x).event := by
  simp_rw [cut_eq]
  rw [← Measure.prod_apply_symm A.measurableSet_below,
    Measure.prod_apply A.measurableSet_below]
  exact lintegral_congr_ae (ae_of_all _ fun ω => (volume_strip (A.peak ω)).symm)

/-- The vertical section is a union of rectangles, the horizontal section
a union of simultaneous successes with disjoint supports. -/
private def rectangles (A B : FactorFamily) : Set ((Site → ℝ) × ℝ × ℝ) :=
  {z | z.1 ∈ ((A.cut z.2.1).pair (B.cut z.2.2)).event}

private theorem measurableSet_rectangles (A B : FactorFamily) :
    MeasurableSet (A.rectangles B) := by
  simp only [rectangles, mem_pair_cut, ofPred_exists, ofPred_and]
  have hx : Measurable (fun z : (Site → ℝ) × ℝ × ℝ => z.2.1) :=
    measurable_fst.comp measurable_snd
  have hy : Measurable (fun z : (Site → ℝ) × ℝ × ℝ => z.2.2) :=
    measurable_snd.comp measurable_snd
  refine MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun b => MeasurableSet.inter ?_
    (((measurableSet_lt measurable_const hx).inter
      (measurableSet_lt hx.ennreal_ofReal (a.val.measurable.comp measurable_fst))).inter
      ((measurableSet_lt measurable_const hy).inter
        (measurableSet_lt hy.ennreal_ofReal (b.val.measurable.comp measurable_fst))))
  by_cases h : Disjoint a.val.sites b.val.sites <;> simp [h]

private theorem peak_pair_le_area (A B : FactorFamily) (ω : Site → ℝ) :
    (A.pair B).peak ω ≤ (volume.prod volume) (Prod.mk ω ⁻¹' A.rectangles B) := by
  refine peak_le ?_
  rintro _ ⟨a,ha,b,hb,hd,rfl⟩
  change a.value ω * b.value ω ≤ _
  rw [← volume_strip (a.value ω), ← volume_strip (b.value ω), ← Measure.prod_prod]
  exact measure_mono fun z hz => (mem_pair_cut A B z.1 z.2 ω).mpr
    ⟨⟨a,ha⟩, ⟨b,hb⟩, hd, hz⟩

private theorem cut_pair_le (A B : FactorFamily) (x y : ℝ) :
    iid μ ((A.cut x).pair (B.cut y)).event ≤
      iid μ (A.cut x).event * iid μ (B.cut y).event := by
  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _)
    (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))).mp
  rw [ENNReal.toReal_mul]
  exact PathFamily.pair_le μ (A.cut x) (B.cut y)

/-- No integrability restriction on either peak is needed. -/
theorem mean_pair_le (A B : FactorFamily) :
    (A.pair B).mean μ ≤ A.mean μ * B.mean μ := by
  let ν : Measure (ℝ × ℝ) := volume.prod volume
  have hm := measurableSet_rectangles A B
  refine le_trans (b := ((iid μ).prod ν) (A.rectangles B)) ?_ ?_
  · rw [Measure.prod_apply hm]
    exact lintegral_mono (peak_pair_le_area A B)
  · rw [Measure.prod_apply_symm hm, mean_eq_lintegral_cut μ A, mean_eq_lintegral_cut μ B,
      ← lintegral_prod_mul (measurable_cut_mass μ A).aemeasurable
        (measurable_cut_mass μ B).aemeasurable]
    exact lintegral_mono fun z => cut_pair_le μ A B z.1 z.2

end LPP.Tube.FactorFamily
