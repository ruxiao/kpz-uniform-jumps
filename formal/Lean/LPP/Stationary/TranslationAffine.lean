module

public import LPP.Stationary.TranslationSum
import Mathlib.Tactic.Linarith

/-!
# The initial affine comparison, p. 34

The four-point inequality controls the output difference on each translation
segment. Approaching each crossed level from below transfers the comparison
to the crossing reward. Summing the output lengths then gives exactly `p + 1`
as soon as the last column lies beyond the cutoff.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set

namespace LPP.Stationary

variable {φ I J : ℝ → ℝ} {C D a b t : ℝ}

/-- A bound on the difference of the outputs gives a lower reward at every
crossed level, including the right endpoint of the output interval. -/
theorem le_crossingReward_of_sub_le (hφ : Continuous φ) (hm : Monotone φ)
    (hb : ∀ x, |φ x| ≤ C) (hj : Continuous J) (hab : a ≤ b)
    (hD : ∀ x ∈ Icc a b, J x - I x ≤ D) (ht : t ∈ Ioc (J a) (J b)) :
    C - φ D ≤ crossingReward I J t (fun i => C - φ (t - i)) (Icc a b) b := by
  unfold crossingReward terminalReward
  rw [ite_eq_right (not_lt.mpr ht.2), sub_zero]
  have hc : Continuous (fun x => C - φ x) := continuous_const.sub hφ
  apply le_of_tendsto (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi D) (hc.tendsto D))
  filter_upwards [self_mem_nhdsWithin] with d hd
  have hd' : D < d := hd
  have hu : max (J a) (t + D - d) < t := max_lt ht.1 (by linarith only [hd'])
  obtain ⟨x, hx, hxj⟩ := intermediate_value_Icc hab hj.continuousOn
    (show max (J a) (t + D - d) ∈ Icc (J a) (J b) from
      ⟨le_max_left .., hu.le.trans ht.2⟩)
  have hl : t + D - d ≤ J x := hxj.symm ▸ le_max_right _ _
  have he : J x < t := hxj.symm ▸ hu
  have hle : t - I x ≤ d := by linarith only [hl, hD x hx]
  exact (sub_le_sub le_rfl (hm hle)).trans (le_levelReward (I := I) (J := J)
    (travel_test_bdd hb t) hx he)

theorem le_travel_of_sub_le (hφ : Continuous φ) (hm : Monotone φ) (hb : ∀ x, |φ x| ≤ C)
    (hi : Continuous I) (hj : Continuous J) (hI : Monotone I) (hJ : Monotone J)
    (hab : a ≤ b) (hD : ∀ x ∈ Icc a b, J x - I x ≤ D) :
    (J b - J a) * (C - φ D) ≤ travel φ C I J a b := by
  have hint : Integrable ((Ioc (J a) (J b)).indicator (fun _ => C - φ D)) volume :=
    (integrable_indicator_iff measurableSet_Ioc).2 (integrableOn_const measure_Ioc_lt_top.ne)
  have he : (∫ t, (Ioc (J a) (J b)).indicator (fun _ => C - φ D) t) =
      (J b - J a) * (C - φ D) := by
    rw [integral_indicator_const _ measurableSet_Ioc, Real.volume_real_Ioc,
      max_eq_left (sub_nonneg.mpr (hJ hab)), smul_eq_mul]
  rw [← he]
  refine integral_mono hint (integrable_crossingReward hφ hm hb hi hj hI hJ hab) fun t => ?_
  by_cases ht : t ∈ Ioc (J a) (J b)
  · rw [indicator_of_mem ht]
    exact le_crossingReward_of_sub_le hφ hm hb hj hab hD ht
  · rw [indicator_of_notMem ht]
    exact crossingReward_nonneg _ _ _ (travel_test_bdd hb _) (right_mem_Icc.mpr hab)

variable {p : ℝ} {ω : Environment} {s : ℕ} {i j : ℤ}

theorem affine_translation_bounds (hp : 0 ≤ p) (k : ℤ) :
    let h := fun k : ℤ => -p * k
    h k ≤ h (k-1) + 1 ∧ h (k-1) + 1 - h k ≤ p + 1 := by
  simp only [Int.cast_sub, Int.cast_one]
  constructor <;> linarith

theorem abs_affine_translation_le (hp : 0 ≤ p) (k : ℤ) :
    |-p * ((k-1 : ℤ) : ℝ) + 1 - -p * k| ≤ p + 1 := by
  have hk := affine_translation_bounds hp k
  rw [abs_of_nonneg (sub_nonneg.mpr hk.1)]
  exact hk.2

theorem le_segmentTravel_affine (hp : 0 ≤ p) (hφ : Continuous φ) (hm : Monotone φ)
    (hb : ∀ x, |φ x| ≤ C) (hji : j ≤ i)
    (hi : HasCutoff ω (fun k => -p * k) s i) (hj : HasCutoff ω (fun k => -p * k) s j)
    (r : ℤ) :
    let h := fun k : ℤ => -p * k
    (segmentStart ω h s j (r-1) - segmentStart ω h s j r) *
      (C - φ (output ω h s j - output ω h s i)) ≤ segmentTravel φ C ω h s i j r := by
  let h := fun k : ℤ => -p * k
  dsimp only [segmentStart]
  rw [← segment_join]
  refine le_travel_of_sub_le hφ hm hb (continuous_output_segment ω h r s i)
    (continuous_output_segment ω h r s j) (monotone_output_segment ..)
    (monotone_output_segment ..) (affine_translation_bounds hp r).1 ?_
  intro x hx
  have hi' := (hi.segment (fun k _ => abs_affine_translation_le hp k) r x).isOutput
  have hj' := (hj.segment (fun k _ => abs_affine_translation_le hp k) r x).isOutput
  exact le_of_add_le_add_right
    (hj.isOutput.affine_segment hi.isOutput hj' hi' hji hx.1 hx.2)

theorem segmentStart_affine_end (hj : HasCutoff ω (fun k => -p * k) s j) :
    let h := fun k : ℤ => -p * k
    segmentStart ω h s j (j-1) = output ω h s j + (p + 1) := by
  dsimp only [segmentStart]
  symm
  refine (hj.isOutput.affine_translation.congr ?_).eq_output
  intro k hk
  rw [segment_start_apply, ite_eq_right (show ¬ k ≤ j-1 by omega)]

theorem eventually_le_sum_segmentTravel_affine (hp : 0 ≤ p)
    (hφ : Continuous φ) (hm : Monotone φ) (hb : ∀ x, |φ x| ≤ C) (hji : j ≤ i)
    (hi : HasCutoff ω (fun k => -p * k) s i) (hj : HasCutoff ω (fun k => -p * k) s j) :
    let h := fun k : ℤ => -p * k
    ∀ᶠ R in atTop, (p + 1) * (C - φ (output ω h s j - output ω h s i)) ≤
      ∑ r ∈ Finset.Icc j R, segmentTravel φ C ω h s i j r := by
  let h := fun k : ℤ => -p * k
  filter_upwards [eventually_ge_atTop j,
    hj.eventually_segmentStart (fun k _ => abs_affine_translation_le hp k)] with R hR he
  have hu := Finset.sum_le_sum (s := Finset.Icc j R)
    (fun r _ => le_segmentTravel_affine hp hφ hm hb hji hi hj r)
  rw [← Finset.sum_mul, sum_segmentStart_sub ω h s hR, he, segmentStart_affine_end hj,
    add_sub_cancel_left] at hu
  exact hu

/-- The affine lower bound after all columns have been translated. -/
theorem le_translationTravel_affine (hp : 0 ≤ p) (hφ : Continuous φ)
    (hm : Monotone φ) (hb : ∀ x, |φ x| ≤ C) (hji : j ≤ i)
    (hi : HasCutoff ω (fun k => -p * k) s i) (hj : HasCutoff ω (fun k => -p * k) s j) :
    let h := fun k : ℤ => -p * k
    (p + 1) * (C - φ (output ω h s j - output ω h s i)) ≤ translationTravel φ C ω h s i j :=
  ge_of_tendsto (tendsto_sum_segmentTravel hφ hm hb ω s i
    (h := fun k => -p * k) (j := j) (fun k _ => affine_translation_bounds hp k))
    (eventually_le_sum_segmentTravel_affine hp hφ hm hb hji hi hj)

end LPP.Stationary
