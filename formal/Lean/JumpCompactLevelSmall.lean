import JumpUniformCompactAllLossStrip
noncomputable section
open Classical MeasureTheory Set LPP.Shape LPP.Landscape
namespace KpzJumpAudit.FiniteLPP

theorem uniform_level_small (r : ℕ) (C₂ ε : ℝ) (hC₂:0<C₂) (hε:0<ε) :
    ∃ T₀ : ℕ,0<T₀ ∧ ∀ (T : ℕ),T₀≤T→∀ d : ℝ,
      let μ := LPP.uniformWeights
      let b := intercept (simplex μ) d
      let A := timeScale T (μ:Measure ℝᵒᵈ) b d
      let W := (timeWidth T (μ:Measure ℝᵒᵈ) b d ((r:ℝ)^4):ℝ)
      A^2≤C₂*W→A/T<ε := by
  let T₀ := ⌈2*C₂/ε^2⌉₊+1
  refine ⟨T₀,by unfold T₀;omega,?_⟩
  intro T hT d
  dsimp only
  let μ := LPP.uniformWeights
  let b := intercept (simplex μ) d
  let A := timeScale T (μ:Measure ℝᵒᵈ) b d
  let W := timeWidth T (μ:Measure ℝᵒᵈ) b d ((r:ℝ)^4)
  intro hreverse
  change A^2≤C₂*(W:ℝ) at hreverse
  have hTpos : 0<T := by unfold T₀ at hT;omega
  have hTr : 0<(T:ℝ) := by exact_mod_cast hTpos
  have hW : W≤T+1 := by unfold W timeWidth timeBand;exact (Finset.card_filter_le _ _).trans_eq (by simp)
  have hWr : (W:ℝ)≤2*T := by
    have h := (show (W:ℝ)≤T+1 by exact_mod_cast hW)
    have ht : (1:ℝ)≤T := by exact_mod_cast hTpos
    linarith
  have hTε : 2*C₂<ε^2*T := by
    have h : 2*C₂/ε^2<(T:ℝ) := (Nat.le_ceil (2*C₂/ε^2)).trans_lt
      (by exact_mod_cast (show ⌈2*C₂/ε^2⌉₊<T by unfold T₀ at hT;omega))
    nlinarith only [(div_lt_iff₀ (sq_pos_of_pos hε)).mp h]
  apply (div_lt_iff₀ hTr).2
  by_contra! H
  have hsq := pow_le_pow_left₀ (by positivity : 0≤ε*T) H 2
  have hmul := mul_le_mul_of_nonneg_left hWr hC₂.le
  have hmul' := mul_lt_mul_of_pos_right hTε hTr
  nlinarith only [hsq,hreverse,hmul,hmul']

#print axioms uniform_level_small
end KpzJumpAudit.FiniteLPP
