module

public import LPP.Directional.BarrierTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A uniform stretched exponential bound for the horizontal barrier, p. 49

The event is a countable union over all possible columns. Grouping columns
by the integer part of the square root of their normalized distance gives
a geometric series, with a bound uniform over all admissible widths.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Real
open scoped ENNReal

namespace LPP.Directional
open Stationary

variable {ν : ProbabilityMeasure State} {p q P B c A ε z : ℝ} {m j : ℤ} {w : ℕ}

/-- Strict exceedance by the random variable `Yε` of p. 49. -/
def barrierEvent (p q : ℝ) (m j : ℤ) (w : ℕ) (A ε z : ℝ) : Set State :=
  {s | ∃ y : ℤ, z < |boundaryScore p q m j y s| / A - ε * |(y : ℝ) - j| / w}

theorem measurableSet_barrierEvent (p q : ℝ) (m j : ℤ) (w : ℕ) (A ε z : ℝ) :
    MeasurableSet (barrierEvent p q m j w A ε z) := by
  simp only [barrierEvent, ofPred_exists]
  refine MeasurableSet.iUnion fun y => measurableSet_lt measurable_const ?_
  exact ((continuous_abs.measurable.comp (measurable_boundaryScore p q m j y)).div_const _).sub
    measurable_const

/-- Only the two-sided maximal moment estimate at the reference site
is needed to control all the horizontal increments. -/
theorem barrier_tail_of_maximal
    (h : ∀ r : ℝ, 1 ≤ r → ∀ k : ℕ,
      eLpNorm (centeredMax p q (j, m) (1, 0) k) (ENNReal.ofReal r) (ν : Measure State) ≤
        ENNReal.ofReal (B * r * √(k : ℝ)))
    (hw : 0 < w) (hA : √(w : ℝ) ≤ A) (hε : 0 < ε) (hc : 0 < c)
    (hsmall : 4 * B * c ≤ exp (-1) * min 1 ε) (hz : 1 ≤ z) :
    (ν : Measure State).real (barrierEvent p q m j w A ε z) ≤
      exp 1 / (1 - exp (-c)) * exp (-c * √z) := by
  have hw' : 0 < (w : ℝ) := by exact_mod_cast hw
  have ha := (Real.sqrt_pos.mpr hw').trans_le hA
  have hz' := zero_lt_one.trans_le hz
  let E (n : ℕ) := {s | (z + ε * (n : ℝ) ^ 2) * A <
    centeredMax p q (j, m) (1, 0) ((n + 1) ^ 2 * w) s}
  refine barrier_sum hc E ?_ (fun n => probability_le_of_eLpNorm (by positivity) ?_)
  · rintro s ⟨y, hy⟩
    obtain ⟨n, hn, hr⟩ := barrier_shell_index hw y j
    refine mem_iUnion.mpr ⟨n, lt_of_lt_of_le ?_ (boundaryScore_le_centeredMax p q m j hr s)⟩
    rw [← lt_div_iff₀ ha]
    rw [mul_div_assoc] at hy
    linarith only [hy, mul_le_mul_of_nonneg_left hn hε.le]
  · intro hr
    exact (h _ hr _).trans (ENNReal.ofReal_le_ofReal (barrier_moment_order hA hsmall hε hz n))

/-- Constants for the barrier depend only on the common upper bound `P`
on the parameter in `horizontalConstant`, and on the fixed penalty `ε`.
This allows both `p + 1` and a common upper parameter from Lemma 3.1. -/
theorem barrier_tail (hP : 0 ≤ P) (hε : 0 < ε) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ {ν : ProbabilityMeasure State}, (∀ z, ν.map (shift z) = ν) →
      ∀ {p T : ℝ}, HorizontalMoments ν p (horizontalConstant T) → 0 ≤ T → T ≤ P →
      ∀ (q : ℝ) (m j : ℤ) {w : ℕ}, 0 < w → ∀ {A : ℝ}, √(w : ℝ) ≤ A →
      ∀ {z : ℝ}, 0 ≤ z →
        (ν : Measure State).real (barrierEvent p q m j w A ε z) ≤ C * exp (-c * √z) := by
  let B := 1 + 128 * horizontalFactor P
  have hB : 0 < B := by
    have := horizontalFactor_nonneg hP
    unfold B
    positivity
  let c := exp (-1) * min 1 ε / (4 * B)
  have hc : 0 < c := by unfold c; positivity
  have hc' : 4 * B * c ≤ exp (-1) * min 1 ε :=
    (mul_div_cancel₀ _ (by positivity : 4 * B ≠ 0)).le
  let C := exp 1 / (1 - exp (-c))
  have hC : 0 < C := div_pos (exp_pos _) (sub_pos.mpr
    (exp_lt_one_iff.mpr (neg_neg_of_pos hc)))
  refine ⟨c, C + exp c, hc, by positivity, ?_⟩
  intro ν hs p T hh hT ht q m j w hw A hA z hz
  rw [add_mul]
  rcases le_total z 1 with h | h
  · refine measureReal_le_one.trans (le_add_of_nonneg_of_le (by positivity) ?_)
    rw [← exp_add, one_le_exp_iff]
    have ht' : √z ≤ 1 := by simpa using sqrt_le_sqrt h
    linarith only [mul_le_mul_of_nonneg_left ht' hc.le]
  refine le_add_of_le_of_nonneg (barrier_tail_of_maximal ?_ hw hA hε hc hc' h) (by positivity)
  intro r hr k
  refine (centeredMax_horizontal hs hh hT q (j, m) hr k).trans (ENNReal.ofReal_le_ofReal ?_)
  have hfactor : horizontalFactor T ≤ horizontalFactor P := by
    unfold horizontalFactor
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hb : 128 * horizontalFactor T ≤ B := by unfold B; linarith only [hfactor]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb (zero_le_one.trans hr))
    (sqrt_nonneg _)

/-- Specialization uniform over all admissible labels bounded by `p₁`. -/
theorem uniform_barrier (p₁ : ℝ) (hε : 0 < ε) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ {ν : ProbabilityMeasure State}, (∀ z, ν.map (shift z) = ν) →
      ∀ {p : ℝ}, HorizontalMoments ν p (horizontalConstant (p + 1)) →
      0 ≤ p → p ≤ p₁ →
      ∀ (q : ℝ) (m j : ℤ) {w : ℕ}, 0 < w → ∀ {A : ℝ}, √(w : ℝ) ≤ A →
      ∀ {z : ℝ}, 0 ≤ z →
        (ν : Measure State).real {s | ∃ y : ℤ,
          z < |boundaryScore p q m j y s| / A - ε * |(y : ℝ) - j| / w} ≤
          C * exp (-c * √z) := by
  obtain ⟨c, C, hc, hC, h⟩ := barrier_tail (le_max_left 0 (p₁ + 1)) hε
  refine ⟨c, C, hc, hC, ?_⟩
  intro ν hs p hh hp hp₁ q m j w hw A hA z hz
  exact h hs hh (by linarith) ((add_le_add hp₁ le_rfl).trans (le_max_right _ _)) q m j hw hA hz

end LPP.Directional
