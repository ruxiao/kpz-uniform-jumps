import JumpAncestorTailDecay

noncomputable section
open Real
namespace KpzJumpAudit
/-- A quantitative polynomial majorant for the exact ancestor-count
tail expression. k=21 dominates l^9 times the stretched exponential
and leaves a summable block-weight margin. -/
theorem packing_tail_polynomial (k : ℕ) (γ C δ : ℝ) (hγ : 0<γ) (hC : 0≤C)
    (hδ : 0<δ) (hδ' : δ<1) (Q : ℕ) (hQ : 0<Q) :
    ∃ K : ℝ,0≤K ∧ ∀ l : ℕ,2*Q≤l →
      C*exp (-γ*√(l:ℝ))+(Q:ℝ)*(l:ℝ)^9*δ^(l/Q)≤K/(l:ℝ)^k := by
  let η := (-Real.log δ)/(2*(Q:ℝ))
  have hη : 0<η := div_pos (neg_pos.mpr (Real.log_neg hδ hδ')) (by positivity)
  let A := (Nat.factorial (2*(k+9)):ℝ)/γ^(2*(k+9))
  let B := (Nat.factorial (2*(k+9)):ℝ)/η^(2*(k+9))
  refine ⟨C*A+Q*B,by positivity,?_⟩
  intro l hl
  have hl1 : (1:ℝ)≤l := by exact_mod_cast (show 1≤l by omega)
  have hl0 : (0:ℝ)<l := by linarith
  have h1 : exp (-γ*√(l:ℝ))≤A/(l:ℝ)^(k+9) := exp_sqrt_polynomial γ l hγ hl0 (k+9)
  have h2 : δ^(l/Q)≤B/(l:ℝ)^(k+9) :=
    (geometric_block_sqrt δ hδ hδ' Q l hQ hl).trans (exp_sqrt_polynomial η l hη hl0 (k+9))
  have hpow : (l:ℝ)^k≤(l:ℝ)^(k+9) := pow_le_pow_right₀ hl1 (by omega)
  have hA : 0≤A := by unfold A;positivity
  have h1' : exp (-γ*√(l:ℝ))≤A/(l:ℝ)^k :=
    h1.trans (div_le_div_of_nonneg_left hA (by positivity) hpow)
  have h2' := mul_le_mul_of_nonneg_left h2 (show 0≤(Q:ℝ)*(l:ℝ)^9 by positivity)
  have hfactor : (Q:ℝ)*(l:ℝ)^9*(B/(l:ℝ)^(k+9))=(Q:ℝ)*B/(l:ℝ)^k := by
    rw [pow_add]; field_simp <;> ring
  rw [hfactor] at h2'
  have H := add_le_add (mul_le_mul_of_nonneg_left h1' hC) h2'
  exact H.trans_eq (by ring)

#print axioms packing_tail_polynomial
end KpzJumpAudit
