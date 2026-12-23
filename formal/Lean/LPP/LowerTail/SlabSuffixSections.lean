module

public import LPP.LowerTail.Short
import Mathlib.Tactic.Linarith

/-!
# Extending a high free score through an independent suffix

Proved, pp. 43–44. Given a successful lower slab, take a maximizing
terminal in that slab. In each section of the product space, the next
slab starts at a fixed site. Translation invariance gives the same
probability of a successful continuation in every such section.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace LPP.LowerTail
open Shape

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {r l : ℤ} {p Z : ℝ}

/-- The lower-slab event may also use arbitrary rows below the origin. -/
theorem freeScore_suffix (hμ : ConditionB μ) (hp : (∫ x, x ∂μ) < p)
    (hr : 0 < r) (hl : 0 < l) {A : Set (Site → ℝ)} (ha : MeasurableSet A)
    (hrows : ∀ ω η, (∀ v : Site, v.2 < r → ω v = η v) → (ω ∈ A ↔ η ∈ A))
    (a b : ℝ) :
    (iid μ).real {η | b ≤ freeScore p (price μ p) hl η} *
      (iid μ).real (A ∩ {ω | a < freeScore p (price μ p) hr ω}) ≤
      (iid μ).real (A ∩ {ω | a + b < freeScore p (price μ p) (add_pos hr hl) ω}) := by
  let q := price μ p
  let B := A ∩ {ω | a < freeScore p q hr ω}
  let C := {η | b ≤ freeScore p q hl η}
  let D := A ∩ {ω | a + b < freeScore p q (add_pos hr hl) ω}
  have hb : MeasurableSet B :=
    ha.inter (measurableSet_lt measurable_const (measurable_freeScore ..))
  have hc : MeasurableSet C := measurableSet_le measurable_const (measurable_freeScore ..)
  have hd : MeasurableSet D :=
    ha.inter (measurableSet_lt measurable_const (measurable_freeScore ..))
  have hj := joinRows_preserving μ r
  have hfull := hj.quasiMeasurePreserving.ae (freeScore_spec hμ hp (add_pos hr hl)).1
  change (iid μ).real C * (iid μ).real B ≤ (iid μ).real D
  rw [← hj.measureReal_preimage hd.nullMeasurableSet, measureReal_def, measureReal_def,
    measureReal_def, ← ENNReal.toReal_mul]
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  rw [Measure.prod_apply (hd.preimage hj.measurable), ← setLIntegral_const,
    ← lintegral_indicator hb]
  apply lintegral_mono_ae
  filter_upwards [Measure.ae_ae_of_ae_prod hfull, freeScore_attained hμ hp hr] with ω hf hω
  by_cases hw : ω ∈ B
  · rw [indicator_of_mem hw]
    obtain ⟨i, hi⟩ := hω
    have ht := iid_translate μ (i, r)
    rw [← ht.measure_preimage hc.nullMeasurableSet]
    apply measure_mono_ae
    filter_upwards [hf, ht.quasiMeasurePreserving.ae (freeScore_attained hμ hp hl)] with η he ho
    intro hη
    obtain ⟨j, hj'⟩ := ho
    refine ⟨(hrows ω (joinRows r (ω,η)) (fun _ hv ↦ (ite_eq_left hv).symm)).mp hw.1, ?_⟩
    have ht₁ : a < freeScore p q hr ω := hw.2
    have ht₂ : b ≤ freeScore p q hl (translate (i, r) η) := hη
    have hle := (endpoint_joinRows ω η p q hr hl i j).trans
      ((free_le_iff he _).mp le_rfl (i + j))
    rw [← hi, ← hj'] at hle
    exact (add_lt_add_of_lt_of_le ht₁ ht₂).trans_le hle
  · rw [indicator_of_notMem hw]
    exact bot_le

theorem freeScore_suffix_probability (hμ : ConditionB μ) (hp : (∫ x, x ∂μ) < p)
    (hl : 0 < l) (hZ : 0 < Z) (hc : freeAbsMean μ p hl ≤ Z / 16) :
    3 / 4 ≤ (iid μ).real {η | -(Z/4) ≤ freeScore p (price μ p) hl η} := by
  let U := freeScore p (price μ p) hl
  let C := {η | -(Z/4) ≤ U η}
  have hm : MeasurableSet C := measurableSet_le measurable_const (measurable_freeScore ..)
  have hbad : (iid μ).real Cᶜ ≤ 1 / 4 := by
    refine le_trans (b := (iid μ).real {η | Z/4 ≤ |U η|}) (measureReal_mono ?_) ?_
    · intro η hη
      have h : U η < -(Z/4) := lt_of_not_ge hη
      exact (show Z/4 ≤ -U η by linarith only [h]).trans (neg_le_abs _)
    · apply le_of_mul_le_mul_left _ (show 0 < Z/4 by positivity)
      have ht := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
        (freeScore_spec hμ hp hl).2.1.abs (Z/4)
      exact ht.trans (hc.trans_eq (by ring))
  rw [probReal_compl_eq_one_sub hm] at hbad
  change 3 / 4 ≤ (iid μ).real C
  linarith only [hbad]

end LPP.LowerTail
