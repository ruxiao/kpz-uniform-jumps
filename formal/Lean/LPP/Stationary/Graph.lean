module

public import LPP.Stationary.Coupling
import Mathlib.Tactic.Linarith

/-! # First update along a translating segment, p. 32 -/

@[expose] public section
noncomputable section
open Set

namespace LPP.Stationary.Coupling

variable {h W y : ℤ → ℝ} {r : ℤ}

/-- U and W are adjusted weights. -/
def insertWeight (W : ℤ → ℝ) (r : ℤ) (U : ℝ) (k : ℤ) : ℝ :=
  if r < k then W (k-1) else if k = r then U else W k

def raised (a U x : ℝ) : ℝ := max x (a+1) + U

def after (h W y : ℤ → ℝ) (r : ℤ) (U x : ℝ) :=
  pair h W y r (Segments.graph (bar h y r) (W (r-1)+1) (raised (y r) U x))

theorem raised_image (hy : RowStep h W y) (hW : 0 ≤ W r)
    (hb : h r ≤ h (r-1)+1) (U : ℝ) :
    raised (y r) U '' Icc (h r) (h (r-1)+1) =
      Icc (y r + (U+1)) (bar h y r + (U+1)) := by
  have hv : h r ≤ y r := by
    rw [hy r]
    exact (le_max_left _ _).trans (le_add_of_nonneg_right hW)
  have hc : Continuous (raised (y r) U) := by unfold raised; fun_prop
  have hm : Monotone (raised (y r) U) :=
    fun x z hx => add_le_add (max_le_max hx le_rfl) le_rfl
  have hl : raised (y r) U (h r) = y r + (U+1) := by
    rw [raised, max_eq_right (by linarith)]
    ring
  have hr : raised (y r) U (h (r-1)+1) = bar h y r + (U+1) := by
    rw [raised, bar, max_comm (h (r-1)+1), max_add_add_right]
    ring
  rw [← hl, ← hr]
  exact Set.Subset.antisymm (image_subset_iff.mpr fun _ hx => ⟨hm hx.1,hm hx.2⟩)
    (intermediate_value_Icc hb hc.continuousOn)

theorem after_above (h W y : ℤ → ℝ) (r : ℤ) (U x : ℝ) {k : ℤ} (hk : r < k) :
    after h W y r U x k = y (k-1)+1 := by simp [after, pair, hk]

@[simp] theorem after_at (h W y : ℤ → ℝ) (r : ℤ) (U x : ℝ) :
    after h W y r U x r = raised (y r) U x := by
  simp [after, Segments.graph]

/-- Above r the output is translated. Below r it uses the unchanged weights. -/
theorem after_step (hy : RowStep h W y) (r : ℤ) (U x : ℝ) (hU : 0 ≤ U) :
    RowStep (segment h r x) (insertWeight W r U) (after h W y r U x) := by
  intro k
  rcases lt_trichotomy k r with hk | rfl | hk
  · have h1 : insertWeight W r U k = W k := by simp [insertWeight,hk.not_gt,hk.ne]
    have h2 : segment h r x k = h k := by simp [segment,hk]
    rw [h1,h2]
    rcases (show k ≤ r-1 by omega).eq_or_lt with he | he
    · subst k
      rw [sub_add_cancel, after_at]
      have ha : y r ≤ raised (y r) U x := by
        unfold raised
        linarith [le_max_right x (y r + 1)]
      unfold after
      rw [pair_prev]
      simp only [Segments.graph, bar, max_comm (y r) (h (r-1)), max_assoc,
        max_eq_right ha]
      ring
    · exact pair_rec _ he
  · rw [after_at, after_above h W y k U x (by omega)]
    simp [segment, insertWeight, raised]
  · rw [after_above h W y r U x hk, after_above h W y r U x (by omega)]
    simp only [segment,insertWeight,ite_eq_left hk,ite_eq_right hk.not_gt,
      ite_eq_right hk.ne', add_sub_cancel_right]
    rw [hy (k-1), sub_add_cancel, max_add_add_right]
    ring

end LPP.Stationary.Coupling
