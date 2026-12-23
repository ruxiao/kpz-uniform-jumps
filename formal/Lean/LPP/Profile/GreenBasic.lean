module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.Linarith

/-!
# Oriented translation integrals and partial derivatives, pp. 53–54

The test and the output may have corners. The integral uses the ordinary
derivative of the output, whose values at isolated corners do not matter.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Topology
open scoped NNReal Interval

namespace LPP.Profile

def lineIntegral (F J : ℝ → ℝ) (a b : ℝ) : ℝ :=
  ∫ t in a..b, F t * deriv J t

variable {F G J K : ℝ → ℝ} {a b c : ℝ} {L : ℝ≥0}

@[simp] theorem lineIntegral_self (F J : ℝ → ℝ) (a : ℝ) : lineIntegral F J a a = 0 :=
  intervalIntegral.integral_same

@[simp] theorem lineIntegral_const (F : ℝ → ℝ) (c a b : ℝ) :
    lineIntegral F (fun _ => c) a b = 0 := by simp [lineIntegral]

theorem lineIntegral_symm (F J : ℝ → ℝ) (a b : ℝ) :
    lineIntegral F J a b = - lineIntegral F J b a :=
  intervalIntegral.integral_symm _ _

theorem lineIntegral_congr (hf : EqOn F G (uIoo a b)) (hj : EqOn J K (uIoo a b)) :
    lineIntegral F J a b = lineIntegral G K a b := by
  apply intervalIntegral.integral_congr_uIoo
  intro t ht
  have he : J =ᶠ[𝓝 t] K := (isOpen_Ioo.eventually_mem ht).mono (fun _ hx => hj hx)
  dsimp only
  rw [hf ht, he.deriv_eq]

theorem lineIntegral_add_const (F J : ℝ → ℝ) (a b c : ℝ) :
    lineIntegral F (fun t => J t + c) a b = lineIntegral F J a b := by
  simp only [lineIntegral, deriv_add_const]

theorem lineIntegral_shift (F J : ℝ → ℝ) (a b c : ℝ) :
    lineIntegral (fun t => F (t+c)) (fun t => J (t+c)) a b =
      lineIntegral F J (a+c) (b+c) := by
  simp only [lineIntegral, deriv_comp_add_const]
  exact intervalIntegral.integral_comp_add_right (fun t => F t * deriv J t) c

theorem lineIntegrable (hf : Continuous F) (hj : LipschitzWith L J) (a b : ℝ) :
    IntervalIntegrable (fun t => F t * deriv J t) volume a b :=
  hj.lipschitzOnWith.absolutelyContinuousOnInterval.intervalIntegrable_deriv.continuousOn_mul
    hf.continuousOn

theorem lineIntegral_add (hf : Continuous F) (hj : LipschitzWith L J) (a b c : ℝ) :
    lineIntegral F J a b + lineIntegral F J b c = lineIntegral F J a c :=
  intervalIntegral.integral_add_adjacent_intervals (lineIntegrable hf hj a b)
    (lineIntegrable hf hj b c)

theorem abs_lineIntegral_le (hj : LipschitzWith L J) {C : ℝ}
    (hf : ∀ t ∈ [[a,b]], |F t| ≤ C) : |lineIntegral F J a b| ≤ C * L * |b-a| := by
  rw [← Real.norm_eq_abs]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro t ht
  rw [norm_mul, Real.norm_eq_abs (F t)]
  exact mul_le_mul (hf t (Ioc_subset_Icc_self ht)) (norm_deriv_le_of_lipschitz hj)
    (norm_nonneg _) ((abs_nonneg _).trans (hf t (Ioc_subset_Icc_self ht)))

/-- At the switching point the clipped affine function attains a local
minimum, so Lean's total derivative also gives zero there. -/
theorem deriv_clipped (r p t : ℝ) :
    deriv (fun x => max r (x+p)) t = if r < t+p then 1 else 0 := by
  split
  · rename_i h
    have he : (fun x => max r (x+p)) =ᶠ[𝓝 t] (fun x => x+p) := by
      filter_upwards [lt_mem_nhds (show r-p < t by linarith)] with x hx
      exact max_eq_right (by linarith)
    rw [he.deriv_eq]
    exact ((hasDerivAt_id' t).add_const p).deriv
  · rename_i h
    have hm : IsLocalMin (fun x => max r (x+p)) t := by
      exact Eventually.of_forall fun x => (max_eq_left (not_lt.mp h)).trans_le (le_max_left _ _)
    exact hm.deriv_eq_zero

def du (F : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ := deriv (fun t => F (t,z.2)) z.1
def dv (F : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ := deriv (fun t => F (z.1,t)) z.2

def curl (F J : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ := du F z * dv J z - dv F z * du J z

section
variable {H : ℝ × ℝ → ℝ}

theorem measurable_du (hh : Continuous H) : Measurable (du H) :=
  (measurable_deriv_with_param (f := fun v u => H (u,v))
    (show Continuous (fun z : ℝ × ℝ => H (z.2,z.1)) from hh.comp continuous_swap)).comp
      measurable_swap

theorem measurable_dv (hh : Continuous H) : Measurable (dv H) :=
  measurable_deriv_with_param (f := fun u v => H (u,v)) hh

theorem lipschitz_horizontal (hh : LipschitzWith L H) (v : ℝ) :
    LipschitzWith L (fun u => H (u,v)) := by
  simpa [Function.comp_def] using hh.comp ((LipschitzWith.id (α := ℝ)).prodMk (LipschitzWith.const v))

theorem lipschitz_vertical (hh : LipschitzWith L H) (u : ℝ) :
    LipschitzWith L (fun v => H (u,v)) := by
  simpa [Function.comp_def] using hh.comp ((LipschitzWith.const u).prodMk (LipschitzWith.id (α := ℝ)))

theorem norm_du_le (hh : LipschitzWith L H) (z : ℝ × ℝ) : ‖du H z‖ ≤ L :=
  norm_deriv_le_of_lipschitz (lipschitz_horizontal hh z.2)

theorem norm_dv_le (hh : LipschitzWith L H) (z : ℝ × ℝ) : ‖dv H z‖ ≤ L :=
  norm_deriv_le_of_lipschitz (lipschitz_vertical hh z.1)

end

end LPP.Profile
