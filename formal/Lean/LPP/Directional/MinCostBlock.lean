module

public import LPP.Directional.MinCostRadius
public import LPP.Directional.Location
public import LPP.Directional.Entrance
public import LPP.LowerTail.MedianCross
import Mathlib.Tactic.Linarith

/-!
# Two horizontal maxima for the interval of starts, p. 50

Keep the same reference point at the top for every start. One lower
horizontal maximum accounts for the starting columns. One upper maximum
accounts for the chosen terminal columns.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace LPP.Directional
open Stationary LowerTail Shape

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {ν : ProbabilityMeasure State}
  {p q : ℝ} {m j : ℤ} {hm : 0 < m} {N : ℕ}

def blockBoundary (p q : ℝ) (m j : ℤ) (N : ℕ) (Y : ℕ → State → ℤ) (s : State) : ℝ :=
  ⨆ i : Fin (N+1), |boundaryScore p q m j (Y i.val s) s|

theorem measurable_blockBoundary (p q : ℝ) (m j : ℤ) (N : ℕ)
    {Y : ℕ → State → ℤ} (hY : ∀ i, Measurable (Y i)) :
    Measurable (blockBoundary p q m j N Y) :=
  Measurable.iSup fun i =>
    continuous_abs.measurable.comp (measurable_boundaryScore_comp p q m j (hY i.val))

theorem le_blockBoundary (p q : ℝ) (m j : ℤ) (Y : ℕ → State → ℤ) {i : ℕ}
    (hi : i ≤ N) (s : State) :
    |boundaryScore p q m j (Y i s) s| ≤ blockBoundary p q m j N Y s := by
  let f (a : Fin (N+1)) := |boundaryScore p q m j (Y a.val s) s|
  exact le_ciSup (Finite.bddAbove_range f) ⟨i,Nat.lt_succ_of_le hi⟩

theorem blockBoundary_le_centeredMax (p q : ℝ) (m j : ℤ) {Y : ℕ → State → ℤ}
    {s : State} {k : ℕ} (hy : ∀ i ≤ N, |Y i s - j| ≤ (k:ℤ)) :
    |blockBoundary p q m j N Y s| ≤ centeredMax p q (j,m) (1,0) k s := by
  rw [abs_of_nonneg (show 0 ≤ blockBoundary p q m j N Y s from
    Real.iSup_nonneg fun _ => abs_nonneg _)]
  exact Real.iSup_le (fun i => boundaryScore_le_centeredMax p q m j
    (hy i.val (Nat.le_of_lt_succ i.isLt)) s) (centeredMax_nonneg ..)

def startBoundary (p q : ℝ) (N : ℕ) : State → ℝ :=
  blockBoundary p q 0 0 N (fun i _ => i)

def finishBoundary (p q : ℝ) (hm : 0 < m) (j : ℤ) (N : ℕ) : State → ℝ :=
  blockBoundary p q m j N (fun i => optColumn p q hm i)

/-- A single centered increment plus the two horizontal terms bounds every
free score. Adding the absolute value of the score from zero then bounds
the positive part as well. -/
theorem freeStartMax_pos_le {s : State} (he : ∀ i, Entrance p q hm i s)
    (j : ℤ) (N : ℕ) :
    max 0 (freeStartMax p q hm N (weights s)) ≤
      entryScore p q m 0 j s + |startBoundary p q N s| +
        |finishBoundary p q hm j N s| + |optScore p q hm 0 s| := by
  let M := freeStartMax p q hm N (weights s)
  have hM : M ≤ entryScore p q m 0 j s + |startBoundary p q N s| +
      |finishBoundary p q hm j N s| := by
    obtain ⟨i, hi, h⟩ := freeStartMax_attained p q hm N (weights s)
    change M = optScore p q hm i s at h
    have h₁ : boundaryScore p q 0 0 i s ≤ |startBoundary p q N s| :=
      (le_abs_self _).trans ((le_blockBoundary p q 0 0 (fun n _ => n) hi s).trans (le_abs_self _))
    have h₂ : -|finishBoundary p q hm j N s| ≤
        boundaryScore p q m j (optColumn p q hm i s) s :=
      (neg_le_neg ((le_blockBoundary p q m j (fun n => optColumn p q hm n) hi s).trans
        (le_abs_self _))).trans (neg_abs_le _)
    have ha : boundaryScore p q 0 0 i s + entryScore p q m 0 j s =
        entryScore p q m i j s := centered_add p q s (i,0) (0,0) (j,m)
    linarith only [h, h₁, h₂, ha, ((he i).sandwich j).1]
  have hu : optScore p q hm 0 s ≤ M :=
    freeScore_le_freeStartMax p q hm (Nat.zero_le N) (weights s)
  exact max_le (by linarith only [hu,hM,neg_abs_le (optScore p q hm 0 s)])
    (hM.trans (le_add_of_nonneg_right (abs_nonneg _)))

end LPP.Directional
