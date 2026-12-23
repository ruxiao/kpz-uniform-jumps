module

public import LPP.Profile.MomentMax

/-! # Uncentered moments on finite sets of stations, p. 52 -/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace LPP.Profile
open Stationary Shape

/-- Absolute maximum on a finite set, taking zero on the empty set. -/
def rowMax (S : Finset ℤ) (h : Row) : ℝ := ⨆ i : S, |h i|

@[fun_prop] theorem measurable_rowMax (S : Finset ℤ) : Measurable (rowMax S) := by
  unfold rowMax
  exact Measurable.iSup fun i => by fun_prop

theorem rowMax_nonneg (S : Finset ℤ) (h : Row) : 0 ≤ rowMax S h :=
  Real.iSup_nonneg fun _ => abs_nonneg _

theorem le_rowMax {S : Finset ℤ} {i : ℤ} (hi : i ∈ S) (h : Row) :
    |h i| ≤ rowMax S h :=
  le_ciSup (Finite.bddAbove_range (fun k : S => |h k|)) ⟨i, hi⟩

variable {S : Finset ℤ} {k : ℕ}

theorem rowMax_le_blockMax (d : ℝ) (t : ℤ) (hS : ∀ i ∈ S, |i| ≤ (k : ℤ)) (s : State) :
    rowMax S (pinned t s) ≤ blockMax d 0 S (pinned t s) + |d| * k := by
  refine Real.iSup_le (fun i => ?_) (add_nonneg (blockMax_nonneg ..) (by positivity))
  have hi : |(i.val : ℝ)| ≤ k := by exact_mod_cast hS i i.property
  have hb := le_blockMax d 0 i.property (pinned t s)
  rw [pinned_zero, sub_zero, Int.cast_zero, sub_zero] at hb
  have hd : |d * (i.val : ℝ)| ≤ |d| * k := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hi (abs_nonneg _)
  have h := abs_sub_le (pinned t s i) (d * i.val) 0
  rw [sub_zero, sub_zero] at h
  exact h.trans (add_le_add hb hd)

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {ν : ProbabilityMeasure State} {p r C : ℝ}
variable (hmax : MaxBound μ p ν C)
include hmax

theorem eLpNorm_rowMax (t : ℤ) (hS : ∀ i ∈ S, |i| ≤ (k : ℤ)) (hr : 1 ≤ r) :
    eLpNorm (rowMax S ∘ pinned t) (ENNReal.ofReal r) (ν : Measure State) ≤
      ENNReal.ofReal (C * r * Real.sqrt k) + ENNReal.ofReal (|Shape.slope μ p| * k) := by
  let d := Shape.slope μ p
  let b := |d| * k
  have hb : 0 ≤ b := by unfold b; positivity
  have hr' : 1 ≤ ENNReal.ofReal r := by simpa using ENNReal.ofReal_le_ofReal hr
  have hm := ((measurable_rowMax S).comp (measurable_pinned t)).aestronglyMeasurable
    (μ := (ν : Measure State))
  refine (eLpNorm_mono_real (g := (blockMax d 0 S ∘ pinned t) + fun _ => b) hm ?_).trans
    ((eLpNorm_add_le hr').trans (add_le_add (eLpNorm_blockMax hmax t 0 (by simpa using hS) hr) ?_))
  · intro s
    rw [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg (rowMax_nonneg ..)]
    exact rowMax_le_blockMax d t hS s
  · rw [eLpNorm_const b (one_pos.trans_le hr').ne' (IsProbabilityMeasure.ne_zero (ν : Measure State)),
      Real.eNorm_eq_ofReal_abs, abs_of_nonneg hb, measure_univ, ENNReal.one_rpow, mul_one]

theorem memLp_rowMax (t : ℤ) (S : Finset ℤ) (hr : 1 ≤ r) :
    MemLp (rowMax S ∘ pinned t) (ENNReal.ofReal r) (ν : Measure State) := by
  have hS (i : ℤ) (hi : i ∈ S) : |i| ≤ ((S.sup Int.natAbs : ℕ) : ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast (Finset.le_sup (f := Int.natAbs) hi)
  exact lt_of_le_of_lt (eLpNorm_rowMax hmax t hS hr) (by finiteness)

theorem memLp_rowMax_law (S : Finset ℤ) (hr : 1 ≤ r) :
    MemLp (rowMax S) (ENNReal.ofReal r) (pinnedLaw ν) := by
  rw [pinnedLaw, memLp_map_measure_iff (measurable_rowMax _).aestronglyMeasurable
    (measurable_H _).aemeasurable, ← show pinned 0 = H 0 from funext pinned_layer_zero]
  exact memLp_rowMax hmax 0 S hr

end LPP.Profile
