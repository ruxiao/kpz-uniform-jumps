import LPP.Landscape.ActualShape
import LPP.Model.Uniform
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Probability.Moments.Basic

noncomputable section
open Classical MeasureTheory Set Real ProbabilityTheory LPP LPP.Shape LPP.Landscape
namespace KpzJumpAudit

theorem uniform_exp_integral :
    (∫ t, Real.exp (4 * (t-1)) ∂uniformWeights) ≤ 1/4 := by
  rw [uniformWeights, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
  have hder (x : ℝ) : HasDerivAt (fun t : ℝ => Real.exp (4 * (t-1))/4) (Real.exp (4*(x-1))) x := by
    convert (((((hasDerivAt_id x).sub_const 1).const_mul 4).exp).div_const 4) using 1 <;> simp only [id_eq] <;> ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hder x) (by exact (continuous_exp.comp ((continuous_id.sub continuous_const).const_mul 4)).intervalIntegrable _ _)]
  norm_num
  have h := Real.exp_pos (-4)
  linarith

#print axioms uniform_exp_integral
end KpzJumpAudit
