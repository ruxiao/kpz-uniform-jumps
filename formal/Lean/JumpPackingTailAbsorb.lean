import JumpAncestorTailDecay

noncomputable section
open Real
namespace KpzJumpAudit

/-- The cost of O(l) deterministic width-W windows can be absorbed
into the original stretched exponential rate. -/
theorem linear_exponential_absorbed (γ x : ℝ) (hγ : 0<γ) (hx : 1≤x) :
    x*exp (-γ*x)≤(2/γ)*exp (-(γ/2)*√x) := by
  have hx₀ : 0≤x := by linarith
  have hs : √x≤x := Real.sqrt_le_iff.mpr ⟨hx₀,by nlinarith [mul_nonneg (sub_nonneg.mpr hx) hx₀]⟩
  have h₁ : (γ/2)*x≤exp ((γ/2)*x) := by
    simpa using Real.pow_div_factorial_le_exp ((γ/2)*x) (by positivity) 1
  have h₂ : x*exp (-(γ/2)*x)≤2/γ := by
    have H := mul_le_mul_of_nonneg_right h₁ (exp_pos (-(γ/2)*x)).le
    have e : exp (γ/2*x)*exp (-(γ/2*x))=1 := by rw [←exp_add,add_neg_cancel,exp_zero]
    rw [neg_mul, e] at H
    rw [neg_mul]
    apply (le_div_iff₀ hγ).2
    nlinarith only [H]
  calc
    _=(x*exp (-(γ/2)*x))*exp (-(γ/2)*x) := by rw [mul_assoc,←exp_add]; congr 2;ring
    _≤(2/γ)*exp (-(γ/2)*x) := mul_le_mul_of_nonneg_right h₂ (exp_pos _).le
    _≤_ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hs (by linarith))) (by positivity)

#print axioms linear_exponential_absorbed
end KpzJumpAudit
