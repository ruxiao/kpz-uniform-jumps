import Mathlib.Tactic

noncomputable section
open Real
namespace KpzJumpAudit.FiniteLPP

theorem visitor_tail_absorb (γ x : ℝ) (hγ : 0< γ) (hx : 1≤ x) :
    x*exp (-γ*√x)≤ (8/γ^2)*exp (-(γ/2)*√x) := by
  have hx0 : 0≤ x := by linarith
  have ht : 0≤ √x := Real.sqrt_nonneg x
  have hsq := Real.sq_sqrt hx0
  have H := Real.pow_div_factorial_le_exp (γ/2*√x) (by positivity) 2
  norm_num at H
  have H' : (γ^2*x/8)≤ exp (γ/2*√x) := by
    convert H using 1 <;> nlinarith only [hsq]
  have HH := mul_le_mul_of_nonneg_right H' (exp_pos (-(γ/2*√x))).le
  rw [←exp_add,add_neg_cancel,exp_zero] at HH
  have hg : 0< γ^2 := sq_pos_of_pos hγ
  have h₁ : x*exp (-(γ/2*√x))≤ 8/γ^2 := by
    apply (le_div_iff₀ hg).2
    nlinarith only [HH]
  calc
    _=(x*exp (-(γ/2)*√x))*exp (-(γ/2)*√x) := by rw [mul_assoc,←exp_add];congr 2;ring
    _≤_ := mul_le_mul_of_nonneg_right (by convert h₁ using 1 <;> ring) (exp_pos _).le

#print axioms visitor_tail_absorb
end KpzJumpAudit.FiniteLPP
