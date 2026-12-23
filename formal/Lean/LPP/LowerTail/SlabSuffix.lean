module

public import LPP.LowerTail.SlabSuffixSections
public import LPP.LowerTail.SlabTest
import Mathlib.Tactic.Ring

/-! # The suffix estimate for (3.18)

Proved, pp. 43–44. A suffix loses at most one quarter of the threshold
with probability at least three quarters, conditional on a successful
lower connection and any other test of rows below the cut.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace LPP.LowerTail
open Shape

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {r l : ℤ} {p Z : ℝ}

theorem slab_suffix (hμ : ConditionB μ) (hp : (∫ x, x ∂μ) < p)
    (hr : 0 < r) (hl : 0 < l) (hZ : 0 < Z) (hc : freeAbsMean μ p hl ≤ Z / 16)
    {A : Set (Site → ℝ)} (ha : MeasurableSet A)
    (hrows : ∀ ω η, (∀ v : Site, v.2 < r → ω v = η v) → (ω ∈ A ↔ η ∈ A)) :
    (3/4) * (iid μ).real (A ∩ freeHigh p (price μ p) hr (3*Z/4)) ≤
      (iid μ).real (A ∩ freeHigh p (price μ p) (add_pos hr hl) (Z/2)) := by
  have h := freeScore_suffix hμ hp hr hl ha hrows (3*Z/4) (-(Z/4))
  rw [show 3*Z/4 + -(Z/4) = Z/2 by ring] at h
  exact (mul_le_mul_of_nonneg_right
    (freeScore_suffix_probability hμ hp hl hZ hc) measureReal_nonneg).trans h

end LPP.LowerTail
