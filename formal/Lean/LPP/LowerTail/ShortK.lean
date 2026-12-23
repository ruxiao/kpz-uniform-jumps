module

public import LPP.LowerTail.ScaleBounds
public import LPP.LowerTail.DisplacementDefect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Approximate additivity of short displacements, p. 42

At the full duration choose the first cost minimizer. At a strictly
shorter positive duration choose the free terminal median. Both choices satisfy
the endpoint cost bound. The displacement defect estimate then gives
(3.12), including the extension to twice the original height.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set

namespace LPP.LowerTail
open Shape

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {m r i : ℤ} {p H B L : ℝ}

/-- The choice in (3.12) for durations between zero and `m`. -/
def shortK (μ : Measure ℝ) [IsProbabilityMeasure μ] (p : ℝ) {m : ℤ} (hm : 0 < m)
    (r : ℤ) : ℕ :=
  if r = m then firstMin μ p hm else if hr : 0 < r then freeMedian μ p hr else 0

@[simp] theorem shortK_zero (μ : Measure ℝ) [IsProbabilityMeasure μ] (p : ℝ) (hm : 0 < m) :
    shortK μ p hm 0 = 0 := by simp [shortK, hm.ne]

@[simp] theorem shortK_self (μ : Measure ℝ) [IsProbabilityMeasure μ] (p : ℝ) (hm : 0 < m) :
    shortK μ p hm m = firstMin μ p hm := by simp [shortK]

theorem shortK_of_lt (μ : Measure ℝ) [IsProbabilityMeasure μ] (p : ℝ)
    {hm : 0 < m} (hi : 0 < i) (him : i < m) :
    shortK μ p hm i = freeMedian μ p hi := by simp [shortK, him.ne, hi]

variable (hμ : ConditionB μ)
include hμ

/-- Uniform escape estimate with the full-height endpoint included. -/
theorem shortK_escape (hp : (∫ x, x ∂μ) < p) (hm : 0 < m) (hr : 0 < r) (hrm : r ≤ m)
    (hB : 1 ≤ B) (hL : 1 ≤ L) :
    (iid μ).real (reachesScore p (price μ p) hr
      {k | (L + 100000000) * width μ p hm ≤ |(k : ℝ) - shortK μ p hm r|}
      (-(B * costScale μ p hm))) ≤
      768 * ((B + 64) / L + 1 / Real.sqrt L) := by
  rcases hrm.eq_or_lt with rfl | hlt
  · rw [shortK_self]
    have hu := escape_bound hμ hp (hm := hm) le_rfl hL hB
    have hl := zero_lt_one.trans_le hL
    have he : 192 * (B / L + 1 / Real.sqrt L) ≤
        768 * ((B + 64) / L + 1 / Real.sqrt L) := by
      have hb := zero_lt_one.trans_le hB
      rw [add_div]
      linarith only [div_pos hb hl, div_pos (by norm_num : (0 : ℝ) < 64) hl,
        one_div_pos.mpr (Real.sqrt_pos.mpr hl)]
    refine le_trans (measureReal_mono ?_) (hu.trans he)
    rintro ω ⟨k, hk, hs⟩
    refine ⟨k, ?_, hs⟩
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 100000000))
      (Nat.cast_nonneg (width μ p hm))).trans hk
  · rw [shortK_of_lt μ p hr hlt]
    refine le_trans (measureReal_mono ?_)
      (short_escape_bound hμ hp hm hr hlt (zero_le_one.trans hB) hL)
    rintro ω ⟨k, hk, hs⟩
    refine ⟨k, ?_, hs⟩
    have hc := short_median_near_center hμ hp hm hr hlt
    rw [abs_sub_comm] at hc
    change (L + 100000000) * width μ p hm ≤ |(k : ℝ) - freeMedian μ p hr| at hk
    change L * width μ p hm ≤ |(k : ℝ) - shortCenter μ p hm hlt|
    linarith only [hk, hc, abs_sub_le (k : ℝ) (shortCenter μ p hm hlt) (freeMedian μ p hr)]

/-- The approximate-additivity step of p. 42 under the short endpoint cost estimate. -/
theorem shortK_approx_additive (hH : 0 ≤ H) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (p : ℝ), (∫ x, x ∂μ) < p → ∀ {m : ℤ} (hm : 0 < m),
      (∀ {i : ℤ} (hi : 0 < i), i ≤ m →
        endpointCost μ p hi (shortK μ p hm i) ≤ H * costScale μ p hm) →
      ∀ i j : ℤ, 0 < i → 0 < j → i + j ≤ m →
        |(shortK μ p hm (i + j) : ℝ) - shortK μ p hm i - shortK μ p hm j| ≤
          D * width μ p hm := by
  refine ⟨5 * H + 2, by positivity, ?_⟩
  intro p hp m hm hk
  exact displacement_defect_of_cost hμ hp hm (shortK_zero μ p hm) hH hk

theorem shortK_cost (hp : (∫ x, x ∂μ) < p) (hm : 0 < m)
    (hr : 0 < r) (hrm : r ≤ m) :
    endpointCost μ p hr (shortK μ p hm r) ≤ shortCost * costScale μ p hm := by
  rcases hrm.eq_or_lt with rfl | hlt
  · rw [shortK_self, firstMin_spec hμ hp]
    exact (minCost_le_scale hμ hp hm).trans
      (le_mul_of_one_le_left (costScale_pos hμ hp hm).le shortCost_one)
  · rw [shortK_of_lt μ p hr hlt]
    exact short_median_cost hμ hp hm hr hlt

theorem shortK_defect (hp : (∫ x, x ∂μ) < p) (hm : 0 < m)
    (i j : ℤ) (hi : 0 < i) (hj : 0 < j) (hij : i + j ≤ m) :
    |(shortK μ p hm (i + j) : ℝ) - shortK μ p hm i - shortK μ p hm j| ≤
      (5 * shortCost + 2) * width μ p hm :=
  displacement_defect_of_cost hμ hp hm (shortK_zero μ p hm) shortCost_nonneg
    (fun hi h => shortK_cost hμ hp hm hi h) i j hi hj hij

/-- Both estimates in (3.12), with explicit constants. -/
theorem shortK_estimates (hp : (∫ x, x ∂μ) < p) (hm : 0 < m)
    (hr : 0 < r) (hrm : r ≤ 2 * m) :
    |(displacementTwice (shortK μ p hm) m r : ℝ) - (firstMin μ p hm : ℝ) / m * r| ≤
      (10 * shortCost + 4) * width μ p hm ∧
    absMean (iid μ) (fun ω => endpointValue ω p (price μ p) hr
      (Int.natCast_nonneg (displacementTwice (shortK μ p hm) m r))) ≤
      (shortCost + 13) * costScale μ p hm :=
  displacement_estimates_of_cost hμ hp hm (shortK_zero μ p hm) shortCost_nonneg
    (fun hi h => shortK_cost hμ hp hm hi h) (shortK_self μ p hm) hr hrm

/-- Formula (3.12) with one constant, uniform in the label and both durations. -/
theorem displacement_estimates :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : ℝ), (∫ x, x ∂μ) < p → ∀ {m : ℤ} (hm : 0 < m),
      ∃ k : ℤ → ℕ, k 0 = 0 ∧ k m = firstMin μ p hm ∧
      ∀ {r : ℤ} (hr : 0 < r), r ≤ 2 * m →
        |(k r : ℝ) - (firstMin μ p hm : ℝ) / m * r| ≤ C * width μ p hm ∧
        absMean (iid μ) (fun ω => endpointValue ω p (price μ p) hr (Int.natCast_nonneg (k r))) ≤
          C * costScale μ p hm := by
  refine ⟨10 * shortCost + 13, by linarith only [shortCost_one], ?_⟩
  intro p hp m hm
  refine ⟨displacementTwice (shortK μ p hm) m, ?_, ?_, ?_⟩
  · rw [displacementTwice_of_le _ hm.le, shortK_zero]
  · rw [displacementTwice_of_le _ le_rfl, shortK_self]
  · intro r hr hrm
    obtain ⟨ha, hb⟩ := shortK_estimates hμ hp hm hr hrm
    exact ⟨ha.trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)),
      hb.trans (mul_le_mul_of_nonneg_right (by linarith only [shortCost_nonneg])
        (costScale_pos hμ hp hm).le)⟩

end LPP.LowerTail
