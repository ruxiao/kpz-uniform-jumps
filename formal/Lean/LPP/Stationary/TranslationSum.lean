module

public import LPP.Stationary.Translation
import Mathlib.Tactic.Linarith

/-!
# Summing the rewards over translated columns, pp. 32–34

Consecutive segments share an endpoint. Thus the sum of their output lengths
has a bound independent of the number of segments. For profiles admitting
a finite cutoff the start of a sufficiently distant segment already gives
the original output.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set

namespace LPP.Stationary

variable {φ : ℝ → ℝ} {C B : ℝ} {ω : Environment} {h : ℤ → ℝ} {s : ℕ} {i j R : ℤ}

/-- The sum of the integrated crossing rewards, starting at the output column. -/
def translationTravel (φ : ℝ → ℝ) (C : ℝ) (ω : Environment) (h : ℤ → ℝ)
    (s : ℕ) (i j : ℤ) : ℝ :=
  ⨆ R : ℤ, ∑ r ∈ Finset.Icc j R, segmentTravel φ C ω h s i j r

theorem segment_start_apply (h : ℤ → ℝ) (r k : ℤ) :
    segment h r (h r) k = if k ≤ r then h k else h (k-1) + 1 := by
  unfold segment
  split_ifs <;> first | rfl | subst k; rfl | omega

theorem sum_segmentStart_sub (ω : Environment) (h : ℤ → ℝ) (s : ℕ) (hR : j ≤ R) :
    ∑ r ∈ Finset.Icc j R, (segmentStart ω h s j (r-1) - segmentStart ω h s j r) =
      segmentStart ω h s j (j-1) - segmentStart ω h s j R := by
  obtain ⟨n, rfl⟩ := Int.le.dest hR
  clear hR
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Int.natCast_succ, ← add_assoc]
    have he : Finset.Icc j (j + (n : ℤ) + 1) =
        insert (j + (n : ℤ) + 1) (Finset.Icc j (j + (n : ℤ))) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [he, Finset.sum_insert (by simp), ih, add_sub_cancel_right]
    abel

theorem segmentStart_sub_le (ω : Environment) (s : ℕ) (R : ℤ)
    (hh : ∀ k ≥ j, h k ≤ h (k-1) + 1 ∧ h (k-1) + 1 - h k ≤ B) :
    segmentStart ω h s j (j-1) - segmentStart ω h s j R ≤ B := by
  apply (le_abs_self _).trans
  refine output_abs_sub_le ω s fun k hk => ?_
  rw [segment_start_apply, segment_start_apply, ite_eq_right (show ¬ k ≤ j-1 by omega)]
  split
  · rw [abs_of_nonneg (sub_nonneg.mpr (hh k hk).1)]
    exact (hh k hk).2
  · rw [sub_self, abs_zero]
    exact (sub_nonneg.mpr (hh k hk).1).trans (hh k hk).2

theorem abs_sum_segmentTravel_le (hφ : Continuous φ) (hm : Monotone φ)
    (hb : ∀ x, |φ x| ≤ C) (ω : Environment) (s : ℕ) (i : ℤ)
    (hh : ∀ k ≥ j, h k ≤ h (k-1) + 1 ∧ h (k-1) + 1 - h k ≤ B) (R : ℤ) :
    |∑ r ∈ Finset.Icc j R, segmentTravel φ C ω h s i j r| ≤ (2 * C) * B := by
  have hC := (travel_test_nonneg hb 0 0).trans (travel_test_le hb 0 0)
  by_cases hR : j ≤ R
  · rw [abs_of_nonneg (Finset.sum_nonneg fun r hr =>
      segmentTravel_nonneg hb (hh r (Finset.mem_Icc.mp hr).1).1)]
    refine (Finset.sum_le_sum fun r hr =>
      segmentTravel_le hφ hm hb (hh r (Finset.mem_Icc.mp hr).1).1).trans ?_
    rw [← Finset.mul_sum, sum_segmentStart_sub ω h s hR]
    exact mul_le_mul_of_nonneg_left (segmentStart_sub_le ω s R hh) hC
  · rw [Finset.Icc_eq_empty_of_lt (lt_of_not_ge hR), Finset.sum_empty, abs_zero]
    exact mul_nonneg hC ((sub_nonneg.mpr (hh j le_rfl).1).trans (hh j le_rfl).2)

theorem tendsto_sum_segmentTravel (hφ : Continuous φ) (hm : Monotone φ)
    (hb : ∀ x, |φ x| ≤ C) (ω : Environment) (s : ℕ) (i : ℤ)
    (hh : ∀ k ≥ j, h k ≤ h (k-1) + 1 ∧ h (k-1) + 1 - h k ≤ B) :
    Tendsto (fun R => ∑ r ∈ Finset.Icc j R, segmentTravel φ C ω h s i j r) atTop
      (𝓝 (translationTravel φ C ω h s i j)) := by
  apply tendsto_atTop_ciSup
  · intro R R' hR
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc le_rfl hR)
      fun r hr _ => segmentTravel_nonneg hb (hh r (Finset.mem_Icc.mp hr).1).1
  · refine ⟨2 * C * B, ?_⟩
    rintro _ ⟨R, rfl⟩
    exact (le_abs_self _).trans (abs_sum_segmentTravel_le hφ hm hb ω s i hh R)

theorem abs_translationTravel_le (hφ : Continuous φ) (hm : Monotone φ)
    (hb : ∀ x, |φ x| ≤ C) (ω : Environment) (s : ℕ) (i : ℤ)
    (hh : ∀ k ≥ j, h k ≤ h (k-1) + 1 ∧ h (k-1) + 1 - h k ≤ B) :
    |translationTravel φ C ω h s i j| ≤ 2 * C * B :=
  le_of_tendsto (tendsto_sum_segmentTravel hφ hm hb ω s i hh).abs
    (Eventually.of_forall (abs_sum_segmentTravel_le hφ hm hb ω s i hh))

/-- Perturbing only sites further away than the cutoff does not change the output. -/
theorem HasCutoff.eventually_segmentStart (ho : HasCutoff ω h s j)
    (hh : ∀ k ≥ j, |h (k-1) + 1 - h k| ≤ B) :
    ∀ᶠ R in atTop, segmentStart ω h s j R = output ω h s j := by
  have hB := (abs_nonneg _).trans (hh j le_rfl)
  obtain ⟨N, hN, hcut⟩ := ho B
  obtain ⟨v, hv, hvcut⟩ := hcut h (by intros; simpa using hB)
  filter_upwards [eventually_ge_atTop N] with R hR
  have he (k : ℤ) (hk : j ≤ k) : |Stationary.segment h R (h R) k - h k| ≤ B := by
    rw [segment_start_apply]
    split
    · simpa using hB
    · exact hh k hk
  obtain ⟨w, hw, hwcut⟩ := hcut _ he
  unfold segmentStart
  rw [← hw.eq_output, ← hv.eq_output]
  exact hw.eq_of_cutoff hv hN (fun k hk => by
    rw [segment_start_apply, ite_eq_left (hk.2.trans hR)]) hwcut hvcut

end LPP.Stationary
