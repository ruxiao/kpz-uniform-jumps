module

public import LPP.LowerTail.ShortEscape
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Localizing the short-duration median, p. 41

The free terminal has a high score and is close to the predicted center
with probability at least three quarters. Each closed side of the median
therefore has a high connection near the center with probability at least
one quarter. Taking one such displacement from each side places the median
itself inside the same deterministic window.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace LPP.LowerTail
open Shape

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {m r : ℤ} {p : ℝ}

private theorem short_escape_numerical :
    768 * ((128 + 64) / 100000000 + 1 / Real.sqrt 100000000) ≤ 1 / 8 := by
  have hs : Real.sqrt 100000000 = 10000 := by
    rw [show (100000000 : ℝ) = 10000 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hs]
  norm_num

variable (hμ : ConditionB μ) (hp : (∫ x, x ∂μ) < p)
include hμ hp

theorem short_terminal_localized (hm : 0 < m) (hr : 0 < r) (hrm : r < m) :
    3 / 4 ≤ (iid μ).real {ω | -(128 * costScale μ p hm) ≤ freeScore p (price μ p) hr ω ∧
      |(freeTerminal p (price μ p) hr ω : ℝ) - shortCenter μ p hm hrm| ≤
        100000000 * width μ p hm} := by
  let A := costScale μ p hm
  let W := 100000000 * (width μ p hm : ℝ)
  let c := (shortCenter μ p hm hrm : ℝ)
  let U := freeScore p (price μ p) hr
  let J := freeTerminal p (price μ p) hr
  let G := {ω | -(128 * A) ≤ U ω ∧ |(J ω : ℝ) - c| ≤ W}
  let D := reachesScore p (price μ p) hr {i | W ≤ |(i : ℝ) - c|} (-(128 * A))
  let B := {ω | 128 * A ≤ |U ω|}
  have hd : (iid μ).real D ≤ 1 / 8 :=
    (short_escape_bound hμ hp hm hr hrm (B := 128) (L := 100000000)
      (by norm_num) (by norm_num)).trans short_escape_numerical
  have hb : (iid μ).real B ≤ 1 / 8 := by
    have hA : 0 < A := costScale_pos hμ hp hm
    have ht := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
      (freeScore_spec hμ hp hr).2.1.abs (128 * A)
    apply le_of_mul_le_mul_left _ (show 0 < 128 * A by positivity)
    exact ht.trans ((freeAbsMean_short hμ hp hm hr (by omega)).trans_eq
      (show 16 * A = 128 * A * (1 / 8) by ring))
  have he : (iid μ).real univ ≤ (iid μ).real (G ∪ (B ∪ D)) := by
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae
    filter_upwards [freeTerminal_score hμ hp hr] with ω hω
    intro _
    by_cases hB : 128 * A ≤ |U ω|
    · exact Or.inr (Or.inl hB)
    have hs := (abs_lt.mp (lt_of_not_ge hB)).1.le
    rcases le_total |(J ω : ℝ) - c| W with hj | hj
    · exact Or.inl ⟨hs, hj⟩
    · exact Or.inr (Or.inr ⟨J ω, hj, hs.trans_eq hω⟩)
  rw [probReal_univ] at he
  have h := he.trans ((measureReal_union_le _ _).trans
    (add_le_add le_rfl ((measureReal_union_le _ _).trans (add_le_add hb hd))))
  change 3 / 4 ≤ (iid μ).real G
  linarith only [h]

theorem short_reachesScore_near_center (hm : 0 < m) (hr : 0 < r) (hrm : r < m)
    {S : Set ℕ} (hs : 1 / 2 ≤ (iid μ).real {ω | freeTerminal p (price μ p) hr ω ∈ S}) :
    1 / 4 ≤ (iid μ).real (reachesScore p (price μ p) hr
      {i | i ∈ S ∧ |(i : ℝ) - shortCenter μ p hm hrm| ≤ 100000000 * width μ p hm}
      (-(128 * costScale μ p hm))) := by
  let T := {ω | freeTerminal p (price μ p) hr ω ∈ S}
  let G := {ω | -(128 * costScale μ p hm) ≤ freeScore p (price μ p) hr ω ∧
    |(freeTerminal p (price μ p) hr ω : ℝ) - shortCenter μ p hm hrm| ≤
      100000000 * width μ p hm}
  let E := reachesScore p (price μ p) hr
    {i | i ∈ S ∧ |(i : ℝ) - shortCenter μ p hm hrm| ≤ 100000000 * width μ p hm}
    (-(128 * costScale μ p hm))
  have ht : MeasurableSet T :=
    (measurable_freeTerminal ..) (Set.to_countable S).measurableSet
  have he : (iid μ).real G ≤ (iid μ).real (Tᶜ ∪ E) := by
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae
    filter_upwards [freeTerminal_score hμ hp hr] with ω hω
    rintro ⟨hu, hj⟩
    by_cases hT : ω ∈ T
    · exact Or.inr ⟨_, ⟨hT, hj⟩, hu.trans_eq hω⟩
    · exact Or.inl hT
  have h := (short_terminal_localized hμ hp hm hr hrm).trans (he.trans (measureReal_union_le _ _))
  rw [probReal_compl_eq_one_sub ht] at h
  change 1 / 2 ≤ (iid μ).real T at hs
  change 1 / 4 ≤ (iid μ).real E
  linarith only [h, hs]

theorem short_median_near_center (hm : 0 < m) (hr : 0 < r) (hrm : r < m) :
    |(freeMedian μ p hr : ℝ) - shortCenter μ p hm hrm| ≤ 100000000 * width μ p hm := by
  let k := freeMedian μ p hr
  obtain ⟨hl, hu⟩ := freeMedian_spec μ p hr
  have ha := short_reachesScore_near_center hμ hp hm hr hrm (S := Iic k) hl
  have hb := short_reachesScore_near_center hμ hp hm hr hrm (S := Ici k) hu
  obtain ⟨_, i, ⟨hi, hci⟩, -⟩ :=
    nonempty_of_measureReal_ne_zero ((show (0 : ℝ) < 1 / 4 by norm_num).trans_le ha).ne'
  obtain ⟨_, j, ⟨hj, hcj⟩, -⟩ :=
    nonempty_of_measureReal_ne_zero ((show (0 : ℝ) < 1 / 4 by norm_num).trans_le hb).ne'
  have hik : (i : ℝ) ≤ k := Nat.cast_le.mpr hi
  have hkj : (k : ℝ) ≤ j := Nat.cast_le.mpr hj
  exact abs_le.mpr ⟨(abs_le.mp hci).1.trans (sub_le_sub hik le_rfl),
    (sub_le_sub hkj le_rfl).trans (abs_le.mp hcj).2⟩

theorem short_reachesScore_near_median (hm : 0 < m) (hr : 0 < r) (hrm : r < m)
    {S : Set ℕ} (hs : 1 / 2 ≤ (iid μ).real {ω | freeTerminal p (price μ p) hr ω ∈ S}) :
    1 / 4 ≤ (iid μ).real (reachesScore p (price μ p) hr
      {i | i ∈ S ∧ |(i : ℝ) - freeMedian μ p hr| ≤ 200000000 * width μ p hm}
      (-(128 * costScale μ p hm))) := by
  refine (short_reachesScore_near_center hμ hp hm hr hrm hs).trans (measureReal_mono ?_)
  rintro ω ⟨i, ⟨hi, hc⟩, he⟩
  refine ⟨i, ⟨hi, ?_⟩, he⟩
  have h := short_median_near_center hμ hp hm hr hrm
  rw [abs_sub_comm] at h
  exact (abs_sub_le _ _ _).trans ((add_le_add hc h).trans_eq (by ring))

/-- Both closed sides of the short median have localized high connections. -/
theorem short_escape_median_sides (hm : 0 < m) (hr : 0 < r) (hrm : r < m) :
    1 / 4 ≤ (iid μ).real (reachesScore p (price μ p) hr
      {i | i ≤ freeMedian μ p hr ∧ |(i : ℝ) - freeMedian μ p hr| ≤ 200000000 * width μ p hm}
      (-(128 * costScale μ p hm))) ∧
    1 / 4 ≤ (iid μ).real (reachesScore p (price μ p) hr
      {i | freeMedian μ p hr ≤ i ∧ |(i : ℝ) - freeMedian μ p hr| ≤ 200000000 * width μ p hm}
      (-(128 * costScale μ p hm))) :=
  ⟨short_reachesScore_near_median hμ hp hm hr hrm (S := Iic _) (freeMedian_spec μ p hr).1,
    short_reachesScore_near_median hμ hp hm hr hrm (S := Ici _) (freeMedian_spec μ p hr).2⟩

end LPP.LowerTail
