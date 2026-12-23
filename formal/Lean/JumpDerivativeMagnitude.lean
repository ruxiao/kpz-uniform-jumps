import JumpNeighborPowerSelection
import JumpNeighborContactBasic
import JumpSlopeActualGeometry
noncomputable section
open Classical MeasureTheory Set LPP.Shape LPP.Landscape
namespace KpzJumpAudit.FiniteLPP

/-- Convex tangent at a noncentral point turns a positive deficit into
a derivative lower bound, with no curvature assumption. -/
theorem uniform_deficit_derivative_bound (d x : ℝ) (hx:x∈Ioo (0:ℝ) 1) :
    shapeDeficit LPP.uniformWeights d x≤
      |deriv (simplex LPP.uniformWeights) x-d| * |x-uniformContact d| := by
  have H := actual_deficit_tangent LPP.uniformWeights LPP.uniform_conditionB d x
    (uniformContact d) hx (uniformContact_spec d).1
  rw [(uniformContact_spec d).2] at H
  have H' : shapeDeficit LPP.uniformWeights d x≤ (d-deriv (simplex LPP.uniformWeights) x)*(x-uniformContact d) := by nlinarith only [H]
  refine H'.trans ((le_abs_self _).trans_eq ?_)
  rw [abs_mul,abs_sub_comm d (deriv (simplex LPP.uniformWeights) x)]

#print axioms uniform_deficit_derivative_bound
end KpzJumpAudit.FiniteLPP
