import JumpSlopeActualGeometry
import Mathlib.Analysis.Calculus.LocalExtr.Basic

noncomputable section
open Classical MeasureTheory Set Filter Topology LPP.Shape LPP.Landscape LPP.Directional
namespace KpzJumpAudit.FiniteLPP

/-- Every finite supporting slope of the actual ConditionB simplex is
represented by an interior derivative.  This uses existence and
differentiability only, not strict concavity or uniqueness. -/
theorem actual_slope_represented (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : LPP.ConditionB μ)
    (d : ℝ) : ∃ v∈Ioo (0:ℝ) 1,deriv (simplex μ) v=d := by
  obtain ⟨v,hv,hzero⟩ := actual_deficit_contact_interior μ hμ d
  have hd := (simplex_regular hμ).1 v hv
  have hm : IsLocalMax (fun x=>simplex μ x-d*x) v := by
    have hnear : Icc (0:ℝ) 1∈𝓝 v := Icc_mem_nhds hv.1 hv.2
    filter_upwards [hnear] with x hx
    have H := deficit_nonnegative μ hμ d x hx
    unfold shapeDeficit at H hzero
    linarith only [H,hzero]
  have H := hm.deriv_eq_zero
  change deriv (simplex μ - fun y : ℝ=>d*id y) v=0 at H
  rw [deriv_sub hd (differentiableAt_id.const_mul d)] at H
  change deriv (simplex μ) v-deriv (fun y : ℝ=>d*y) v=0 at H
  rw [deriv_const_mul_id] at H
  exact ⟨v,hv,by linarith⟩

#print axioms actual_slope_represented
end KpzJumpAudit.FiniteLPP
