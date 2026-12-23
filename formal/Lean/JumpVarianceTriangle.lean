import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
noncomputable section
open MeasureTheory Set
namespace KpzJumpAudit

/-- Removing the linear term produces a nonnegative compactly supported
triangle, the exact integrand in the variance identity of §16. -/
def varianceTriangle (x s : ℝ) : ℝ :=
  max 0 (s+x) - max 0 s - (if 0<s then x else 0)

theorem varianceTriangle_nonneg (x s : ℝ) : 0≤varianceTriangle x s := by
  unfold varianceTriangle
  by_cases hs : 0<s
  · rw [if_pos hs,max_eq_right hs.le]
    linarith only [le_max_right (0:ℝ) (s+x)]
  · rw [if_neg hs,max_eq_left (le_of_not_gt hs),sub_zero,sub_zero]
    exact le_max_left _ _

theorem varianceTriangle_pos (x : ℝ) (hx : 0≤x) :
    varianceTriangle x=(Icc (-x) 0).indicator (fun s => s+x) := by
  ext s
  unfold varianceTriangle
  by_cases hmem : s∈Icc (-x) 0
  · rw [indicator_of_mem hmem,if_neg (not_lt.mpr hmem.2),max_eq_left hmem.2,
      max_eq_right (by linarith only [hmem.1] : 0≤s+x)]
    ring
  · rw [indicator_of_notMem hmem]
    by_cases hs : 0<s
    · rw [if_pos hs,max_eq_right hs.le,max_eq_right (by linarith : 0≤s+x)]
      ring
    · have hlt : s< -x := by
        by_contra! H
        exact hmem ⟨H,le_of_not_gt hs⟩
      rw [if_neg hs,max_eq_left (le_of_not_gt hs),max_eq_left (by linarith : s+x≤0)]
      ring

theorem varianceTriangle_neg (x : ℝ) (hx : x≤0) :
    varianceTriangle x=(Ioc 0 (-x)).indicator (fun s => -s-x) := by
  ext s
  unfold varianceTriangle
  by_cases hmem : s∈Ioc 0 (-x)
  · rw [indicator_of_mem hmem,if_pos hmem.1,max_eq_right hmem.1.le,
      max_eq_left (by linarith only [hmem.2] : s+x≤0)]
    ring
  · rw [indicator_of_notMem hmem]
    by_cases hs : 0<s
    · have hlt : -x<s := by
        by_contra! H
        exact hmem ⟨hs,H⟩
      rw [if_pos hs,max_eq_right hs.le,max_eq_right (by linarith : 0≤s+x)]
      ring
    · rw [if_neg hs,max_eq_left (le_of_not_gt hs),max_eq_left (by linarith only [le_of_not_gt hs,hx] : s+x≤0)]
      ring

theorem varianceTriangle_integral (x : ℝ) :
    (∫ s : ℝ, varianceTriangle x s)=x^2/2 := by
  by_cases hx : 0≤x
  · rw [varianceTriangle_pos x hx,integral_indicator measurableSet_Icc,
      integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (by linarith : -x≤0)]
    rw [intervalIntegral.integral_add (f:=fun s : ℝ => s) (g:=fun _ : ℝ => x) (continuous_id.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
      integral_id,intervalIntegral.integral_const]
    simp
    ring
  · rw [varianceTriangle_neg x (le_of_not_ge hx),integral_indicator measurableSet_Ioc,
      ←intervalIntegral.integral_of_le (by linarith : 0≤ -x)]
    rw [intervalIntegral.integral_sub (f:=fun s : ℝ => -s) (g:=fun _ : ℝ => x) (continuous_id.neg.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
      intervalIntegral.integral_neg,integral_id,intervalIntegral.integral_const]
    simp
    ring

#print axioms varianceTriangle_integral
end KpzJumpAudit
