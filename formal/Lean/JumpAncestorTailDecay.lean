import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

noncomputable section
open Real
namespace KpzJumpAudit

/-- Explicit polynomial domination of the stretched exponential.
The proof is a single term of the real exponential power series. -/
theorem exp_sqrt_polynomial (γ x : ℝ) (hγ : 0<γ) (hx : 0<x) (k : ℕ) :
    exp (-γ*√x)≤((Nat.factorial (2*k):ℝ)/γ^(2*k))/x^k := by
  have h := Real.pow_div_factorial_le_exp (γ*√x) (mul_nonneg hγ.le (Real.sqrt_nonneg x)) (2*k)
  have hp : (γ*√x)^(2*k)=γ^(2*k)*x^k := by
    rw [mul_pow,pow_mul (√x),Real.sq_sqrt hx.le]
  rw [hp] at h
  have hf : 0<(Nat.factorial (2*k):ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hG : 0<γ^(2*k) := pow_pos hγ _
  have hX : 0<x^k := pow_pos hx _
  have h' := (div_le_iff₀ hf).mp h
  have hh := mul_le_mul_of_nonneg_right h' (exp_pos (-(γ*√x))).le
  have hExp : exp (γ*√x)*exp (-(γ*√x))=1 := by rw [←exp_add,add_neg_cancel,exp_zero]
  have hh' : (γ^(2*k)*x^k)*exp (-(γ*√x))≤(Nat.factorial (2*k):ℝ) := by
    calc
      _≤exp (γ*√x)*(Nat.factorial (2*k):ℝ)*exp (-(γ*√x)) := hh
      _=(Nat.factorial (2*k):ℝ)*(exp (γ*√x)*exp (-(γ*√x))) := by ring
      _=_ := by rw [hExp,mul_one]
  apply (le_div_iff₀ hX).2
  apply (le_div_iff₀ hG).2
  rw [show -γ*√x=-(γ*√x) by ring]
  convert hh' using 1 <;> ring

/-- The floor in the BKR disjoint witness multiplicity costs at most
a factor of two in the exponential rate beyond 2Q. -/
theorem geometric_block_sqrt (δ : ℝ) (hδ : 0<δ) (hδ' : δ<1)
    (Q l : ℕ) (hQ : 0<Q) (hl : 2*Q≤l) :
    δ^(l/Q)≤exp (-((-Real.log δ)/(2*(Q:ℝ)))*√(l:ℝ)) := by
  have hQ' : 0<(Q:ℝ) := by exact_mod_cast hQ
  have hl' : (1:ℝ)≤l := by exact_mod_cast (show 1≤l by omega)
  have hh : (l:ℝ)≤2*(Q:ℝ)*(l/Q:ℕ) := by
    have hdiv := Nat.mod_add_div l Q
    have hmod := Nat.mod_lt l hQ
    have hm : Q≤Q*(l/Q) := by simpa using Nat.mul_le_mul_left Q (show 1≤l/Q from Nat.div_pos (by omega) hQ)
    exact_mod_cast (show l≤2*Q*(l/Q) by nlinarith only [hdiv,hmod,hm])
  have hs : √(l:ℝ)≤l := Real.sqrt_le_iff.mpr ⟨by linarith,by nlinarith only [hl',mul_nonneg (show 0≤(l:ℝ)-1 by linarith) (show 0≤(l:ℝ) by positivity)]⟩
  have hq : √(l:ℝ)/(2*(Q:ℝ))≤(l/Q:ℕ) := by
    apply (div_le_iff₀ (by positivity : 0<2*(Q:ℝ))).2
    exact hs.trans (by simpa [mul_comm,mul_left_comm,mul_assoc] using hh)
  have hlog : Real.log δ<0 := Real.log_neg hδ hδ'
  conv_lhs => rw [←Real.exp_log hδ,←Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  have H := mul_le_mul_of_nonpos_right hq hlog.le
  rw [show -((-Real.log δ)/(2*(Q:ℝ)))*√(l:ℝ)=
    (√(l:ℝ)/(2*(Q:ℝ)))*Real.log δ by ring]
  exact H

/-- A quantitative polynomial majorant for the exact ancestor-count
tail expression. k=21 dominates l^9 times the stretched exponential
and leaves a summable block-weight margin. -/
theorem ancestor_tail_polynomial (γ C δ : ℝ) (hγ : 0<γ) (hC : 0≤C)
    (hδ : 0<δ) (hδ' : δ<1) (Q : ℕ) (hQ : 0<Q) :
    ∃ K : ℝ,0≤K ∧ ∀ l : ℕ,2*Q≤l →
      C*exp (-γ*√(l:ℝ))+(Q:ℝ)*(l:ℝ)^9*δ^(l/Q)≤K/(l:ℝ)^12 := by
  let η := (-Real.log δ)/(2*(Q:ℝ))
  have hη : 0<η := div_pos (neg_pos.mpr (Real.log_neg hδ hδ')) (by positivity)
  let A := (Nat.factorial 42:ℝ)/γ^42
  let B := (Nat.factorial 42:ℝ)/η^42
  refine ⟨C*A+Q*B,by positivity,?_⟩
  intro l hl
  have hl1 : (1:ℝ)≤l := by exact_mod_cast (show 1≤l by omega)
  have hl0 : (0:ℝ)<l := by linarith
  have h1 : exp (-γ*√(l:ℝ))≤A/(l:ℝ)^21 := exp_sqrt_polynomial γ l hγ hl0 21
  have h2 : δ^(l/Q)≤B/(l:ℝ)^21 :=
    (geometric_block_sqrt δ hδ hδ' Q l hQ hl).trans (exp_sqrt_polynomial η l hη hl0 21)
  have h12 : (l:ℝ)^12≤(l:ℝ)^21 := pow_le_pow_right₀ hl1 (by omega)
  have hA : 0≤A := by unfold A;positivity
  have h1' : exp (-γ*√(l:ℝ))≤A/(l:ℝ)^12 :=
    h1.trans (div_le_div_of_nonneg_left hA (by positivity) h12)
  have h2' := mul_le_mul_of_nonneg_left h2 (show 0≤(Q:ℝ)*(l:ℝ)^9 by positivity)
  have hfactor : (Q:ℝ)*(l:ℝ)^9*(B/(l:ℝ)^21)=(Q:ℝ)*B/(l:ℝ)^12 := by
    field_simp <;> ring
  rw [hfactor] at h2'
  have H := add_le_add (mul_le_mul_of_nonneg_left h1' hC) h2'
  exact H.trans_eq (by ring)

#print axioms exp_sqrt_polynomial
#print axioms geometric_block_sqrt
#print axioms ancestor_tail_polynomial
end KpzJumpAudit
