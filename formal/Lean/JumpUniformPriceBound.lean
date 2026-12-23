import LPP.Landscape.ActualShape
import LPP.Model.Uniform

noncomputable section
open MeasureTheory Set Real LPP LPP.Shape LPP.Landscape
namespace KpzJumpAudit
/-- At least one price lies below the maximum (diagonal) shape value,
at every supporting slope, not only differentiable ones. -/
theorem uniform_min_price (d : ℝ) :
    min (label uniformWeights d) (price uniformWeights (label uniformWeights d)) ≤
      simplex uniformWeights (1/2) := by
  by_cases hd : d ≤ 0
  · have h := (strictMono_label uniform_conditionB).monotone hd
    rw [diagonal_label uniform_conditionB] at h
    exact (min_le_left _ _).trans h
  · have hd' : -d ≤ 0 := by linarith
    have he := (strictMono_label uniform_conditionB).monotone hd'
    rw [diagonal_label uniform_conditionB] at he
    have hp : price uniformWeights (label uniformWeights d) = label uniformWeights (-d) := by
      rw [price_label uniform_conditionB]
      simpa only [neg_neg] using intercept_neg uniform_conditionB (-d)
    rw [hp]
    exact (min_le_right _ _).trans he
#print axioms uniform_min_price
end KpzJumpAudit
