module

public import LPP.Stationary.Translation
import Mathlib.Tactic.Linarith

/-!
# Iterating the row comparison over a finite set of columns

Proved conditional on the one-row comparison, pp. 32–34. On each
interval from `j` through `R` the endpoint terms cancel except for a
nonnegative term at `R + 1`. Discarding this term gives an inequality
that can be iterated at fixed `R`, before taking any limit.
-/

@[expose] public section
noncomputable section
open MeasureTheory

namespace LPP.Stationary

/-- Expected reward on segment `r` after `t` profile updates, with
`s` further rows used to evaluate the two outputs. -/
def averagedSegment (μ : Measure ℝ) [IsProbabilityMeasure μ] (φ : ℝ → ℝ)
    (C p : ℝ) (i j : ℤ) (t s : ℕ) (r : ℤ) : ℝ :=
  ∫ ω, segmentTravel φ C (translate (0, -(t : ℤ)) ω)
    (fun k ↦ profile p (Shape.price μ p) ω (k, -(t : ℤ))) s i j r ∂iid μ

/-- Finite cancellation for the one-row comparison. -/
theorem segment_sum_cancel {j R : ℤ} {E u v : ℤ → ℝ} (hR : j ≤ R)
    (hj : E j = 0) (h : ∀ r, E (r+1) + u r ≤ v r + E r) :
    E (R+1) + ∑ r ∈ Finset.Icc j R, u r ≤ ∑ r ∈ Finset.Icc j R, v r := by
  obtain ⟨n, rfl⟩ := Int.le.dest hR
  clear hR
  induction n with
  | zero => simpa [hj] using h j
  | succ n ih =>
    rw [Int.natCast_succ, ← add_assoc]
    have he : Finset.Icc j (j + (n : ℤ) + 1) =
        insert (j + (n : ℤ) + 1) (Finset.Icc j (j + (n : ℤ))) := by
      ext k
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [he, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    linarith only [ih, h (j + (n : ℤ) + 1)]

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {φ : ℝ → ℝ} {C p : ℝ} {i j : ℤ}
    (hs : ∀ t s : ℕ, ∃ E : ℤ → ℝ, (∀ r, 0 ≤ E r) ∧ E j = 0 ∧
      ∀ r, E (r+1) + averagedSegment μ φ C p i j t (s+1) r ≤
        averagedSegment μ φ C p i j (t+1) s r + E r)
include hs

theorem averagedSegment_step (t s : ℕ) (R : ℤ) :
    ∑ r ∈ Finset.Icc j R, averagedSegment μ φ C p i j t (s+1) r ≤
      ∑ r ∈ Finset.Icc j R, averagedSegment μ φ C p i j (t+1) s r := by
  rcases le_or_gt j R with hR | hR
  · obtain ⟨E, he, hj, h⟩ := hs t s
    exact (le_add_of_nonneg_left (he (R+1))).trans (segment_sum_cancel hR hj h)
  · simp [Finset.Icc_eq_empty_of_lt hR]

theorem averagedSegment_iterate_from (t n : ℕ) (R : ℤ) :
    ∑ r ∈ Finset.Icc j R, averagedSegment μ φ C p i j t n r ≤
      ∑ r ∈ Finset.Icc j R, averagedSegment μ φ C p i j (t+n) 0 r := by
  induction n generalizing t with
  | zero => exact le_rfl
  | succ n ih =>
    rw [show t + n.succ = t + 1 + n by omega]
    exact (averagedSegment_step hs t n R).trans (ih (t+1))

theorem averagedSegment_iterate (n : ℕ) (R : ℤ) :
    ∑ r ∈ Finset.Icc j R, averagedSegment μ φ C p i j 0 n r ≤
      ∑ r ∈ Finset.Icc j R, averagedSegment μ φ C p i j n 0 r := by
  simpa only [zero_add] using averagedSegment_iterate_from hs 0 n R

theorem averagedSegment_le_single {n : ℕ}
    (hzero : ∀ r, j < r → averagedSegment μ φ C p i j n 0 r = 0)
    {R : ℤ} (hR : j ≤ R) :
    ∑ r ∈ Finset.Icc j R, averagedSegment μ φ C p i j 0 n r ≤
      averagedSegment μ φ C p i j n 0 j := by
  refine (averagedSegment_iterate hs n R).trans_eq ?_
  exact Finset.sum_eq_single_of_mem j (Finset.mem_Icc.mpr ⟨le_rfl, hR⟩)
    fun r hr hne ↦ hzero r (lt_of_le_of_ne (Finset.mem_Icc.mp hr).1 (Ne.symm hne))

theorem averagedSegment_le_single_add {n : ℕ}
    (hzero : ∀ r, j < r → averagedSegment μ φ C p i j n 0 r = 0) (N : ℕ) :
    ∑ r ∈ Finset.Icc j (j + N), averagedSegment μ φ C p i j 0 n r ≤
      averagedSegment μ φ C p i j n 0 j :=
  averagedSegment_le_single hs hzero (by omega)

end LPP.Stationary
