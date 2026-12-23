import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

noncomputable section
open Real Filter
open scoped Topology
namespace KpzJumpAudit

theorem poly_exp_rate (c : ℝ) (hc : 0<c) (k : ℕ) :
    Tendsto (fun t : ℝ=> t^k*exp (-c*t)) atTop (𝓝 0) := by
  have H := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
    ((tendsto_const_mul_atTop_of_pos hc).2 tendsto_id)).const_mul ((c^k)⁻¹)
  simp only [Function.comp_def,mul_zero] at H
  refine H.congr fun t=>?_ 
  simp only [id_eq]
  rw [mul_pow]
  field_simp
  <;> ring

theorem ray_error_rate (c d : ℝ) (hc : 0<c) (hd : 0<d) :
    Tendsto (fun t : ℝ=>(t+1)*(2*exp (1-c*√t)+2*(t+1)*exp (-d*t))) atTop (𝓝 0) := by
  have h₁ := ((poly_exp_rate c hc 2).comp Real.tendsto_sqrt_atTop).const_mul (2*exp 1)
  have h₀ := ((poly_exp_rate c hc 0).comp Real.tendsto_sqrt_atTop).const_mul (2*exp 1)
  have h₂ := (poly_exp_rate d hd 2).const_mul 2
  have h₃ := (poly_exp_rate d hd 1).const_mul 4
  have h₄ := (poly_exp_rate d hd 0).const_mul 2
  have H := (((h₁.add h₀).add h₂).add h₃).add h₄
  simp only [mul_zero,add_zero,Function.comp_def] at H
  apply H.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  rw [Real.sq_sqrt ht,show 1-c*√t=1+(-c*√t) by ring,Real.exp_add]
  ring

#print axioms ray_error_rate
end KpzJumpAudit
