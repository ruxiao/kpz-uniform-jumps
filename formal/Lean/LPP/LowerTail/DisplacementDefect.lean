module

public import LPP.LowerTail.DisplacementCosts
public import LPP.LowerTail.ScalesDistance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The displacement defect from short endpoint costs, p. 42

Append the same displacement at height m−r−s to both candidates for
height r+s. Both extended displacements have bounded cost at height m,
so the cost growth estimate at that height puts both near the minimizer.
Subtracting cancels the common appended displacement. This also works
at r+s=m, by using zero for the missing final piece.
-/

@[expose] public section
noncomputable section
open MeasureTheory

namespace LPP.LowerTail
open Shape

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p C B : ℝ}
  {m r : ℤ} {k : ℤ → ℕ} {j : ℕ}
  (hμ : ConditionB μ) (hp : (∫ x, x ∂μ) < p) (hm : 0 < m)
  (h₀ : k 0 = 0) (hC : 0 ≤ C)
  (hk : ∀ {i : ℤ} (hi : 0 < i), i ≤ m →
    endpointCost μ p hi (k i) ≤ C * costScale μ p hm)

include hμ hp hm h₀ hC hk

theorem displacement_complete (hr : 0 < r) (hrm : r ≤ m) (hB : 0 ≤ B)
    (hj : endpointCost μ p hr j ≤ B * costScale μ p hm) :
    |(j : ℝ) + k (m - r) - firstMin μ p hm| ≤ (B + C + 1) * width μ p hm := by
  have hA := costScale_pos hμ hp hm
  have hcost : endpointCost μ p hm (j + k (m - r)) ≤ (B + C) * costScale μ p hm := by
    rw [add_mul]
    rcases hrm.eq_or_lt with rfl | h
    · rw [sub_self, h₀, add_zero]
      exact hj.trans (le_add_of_nonneg_right (mul_nonneg hC hA.le))
    obtain ⟨s, hs, rfl⟩ : ∃ s : ℤ, 0 < s ∧ m = r + s := ⟨m - r, sub_pos.mpr h, by omega⟩
    rw [add_sub_cancel_left]
    exact (endpointCost_add hμ p hr hs j (k s)).trans (add_le_add hj (hk hs (by omega)))
  by_contra! h
  have hfar := endpointCost_far hμ hp (hm := hm) le_rfl
    (show 1 ≤ B + C + 1 by linarith) (j := j + k (m - r)) (by
      rw [Nat.cast_add]
      exact h.le)
  linarith only [hfar, hcost, hA]

/-- Quantitative defect bound from the cost hypothesis alone. -/
theorem displacement_defect_of_cost (i j : ℤ) (hi : 0 < i) (hj : 0 < j)
    (hij : i + j ≤ m) :
    |(k (i + j) : ℝ) - k i - k j| ≤ (5 * C + 2) * width μ p hm := by
  have h₁ := displacement_complete hμ hp hm h₀ hC hk (add_pos hi hj) hij hC
    (hk (add_pos hi hj) hij)
  have hsum := (endpointCost_add hμ p hi hj (k i) (k j)).trans
    (add_le_add (hk hi (by omega)) (hk hj (by omega)))
  rw [← add_mul] at hsum
  have h₂ := displacement_complete hμ hp hm h₀ hC hk (add_pos hi hj) hij
    (add_nonneg hC hC) hsum
  rw [Nat.cast_add] at h₂
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> linarith only [h₁, h₂]

/-- Both estimates in (3.12) for the chosen displacements and their
extension, once the endpoint costs up to m have been bounded. -/
theorem displacement_estimates_of_cost (hkm : k m = firstMin μ p hm)
    (hr : 0 < r) (hrm : r ≤ 2 * m) :
    |(displacementTwice k m r : ℝ) - (firstMin μ p hm : ℝ) / m * r| ≤
      (10 * C + 4) * width μ p hm ∧
    absMean (iid μ) (fun ω ↦ endpointValue ω p (price μ p) hr
      (Int.natCast_nonneg (displacementTwice k m r))) ≤
      (C + 13) * costScale μ p hm := by
  constructor
  · rw [← hkm, show (10 * C + 4) * (width μ p hm : ℝ) =
      2 * ((5 * C + 2) * width μ p hm) by ring]
    exact displacementTwice_bound hm h₀ (by positivity)
      (displacement_defect_of_cost hμ hp hm h₀ hC hk) hr.le hrm
  · rw [add_mul]
    exact displacementTwice_absMean hμ hp hm hkm hk hr hrm

end LPP.LowerTail

