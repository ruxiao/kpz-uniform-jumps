module

public import LPP.Stationary.Horizontal
public import LPP.Stationary.Exponential

/-! # The moment estimate from the horizontal increment test, p. 34 -/

@[expose] public section
noncomputable section
open MeasureTheory

namespace LPP.Stationary

variable {ν : ProbabilityMeasure State} {p : ℝ}

/-- The comparison implies (3.2) with a constant independent of time. -/
theorem IncrementTest.horizontal
    (h : IncrementTest (ν : Measure State) horizontalInput (p + 1)) :
    HorizontalMoments ν p (horizontalConstant (p + 1)) :=
  horizontal_of_mgf (MeasurePreserving.id (ν : Measure State))
    (X := horizontalInput) (fun _ ↦ Filter.EventuallyEq.rfl) h.positive
    (fun k _ hθ ↦ h.mgf k hθ)

/-- Include the zero-step case of (3.2). -/
theorem HorizontalMoments.bound {C : ℝ → ℝ} (h : HorizontalMoments ν p C)
    {r : ℝ} (hr : 1 ≤ r) (n : ℕ) :
    eLpNorm (fun s ↦ increment s 0 (n • (1, 0)) - n * p) (ENNReal.ofReal r)
      (ν : Measure State) ≤ ENNReal.ofReal (C r * Real.sqrt n) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [increment]
  exact h _ hr n hn

end LPP.Stationary

