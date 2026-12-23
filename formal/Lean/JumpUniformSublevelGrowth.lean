import JumpUniformSlopeSensitivityCompact
import JumpSlopeSublevelGrowth

noncomputable section
open Classical MeasureTheory Set Real LPP.Shape LPP.Landscape
namespace KpzJumpAudit.FiniteLPP

/-- Uniform multiplicative growth of the actual mean-deficit sublevels
at the time scale; the first consequence of (17.2) in §17.2. -/
theorem uniform_deficit_width_growth_compact (a e : ℝ) (hae : a≤e) :
    ∃ T₀ : ℕ, ∃ c : ℝ,0<c ∧
      ∀ d∈Icc a e,∀ T : ℕ,T₀≤T →
      let μ := LPP.uniformWeights
      let b := intercept (simplex μ) d
      let A := timeScale T (μ:Measure ℝᵒᵈ) b d
      let s := A/T
      (1+c)*deficitWidth μ d s≤deficitWidth μ d (2*s) := by
  let μ := LPP.uniformWeights
  let hμ := LPP.uniform_conditionB
  obtain ⟨T₁,C,hC,HD⟩ := uniform_slope_sensitivity_compact a e hae
  obtain ⟨r,hr,C₁,C₂,C₃,L,U,hC₁,hC₂,hC₃,hL,hU,Hscale,_⟩ := uniform_all_scales_and_loss_compact a e hae
  let c := 2*L/(C*C₃)
  have hc : 0<c := by unfold c;positivity
  refine ⟨T₁+1,c,hc,?_⟩
  intro d hd T hT
  dsimp only
  let b := intercept (simplex μ) d
  let A := timeScale T (μ:Measure ℝᵒᵈ) b d
  let s := A/T
  let W := timeWidth T (μ:Measure ℝᵒᵈ) b d ((r:ℝ)^4)
  have hTpos : 0<T := by omega
  have hTr : 0<(T:ℝ) := by exact_mod_cast hTpos
  have hA : 0<A := (by norm_num : (0:ℝ)<1).trans_le (timeScale_ge_one T _ b d)
  have hs : 0<s := by unfold s;positivity
  have H' := HD d hd T (by omega)
  have h0 : 2*s<shapeDeficit μ d 0 := by
    by_contra! H
    have H₀ := H' 0 ⟨le_rfl,zero_le_one⟩ H
    exact (lt_irrefl 0) H₀.1.1
  have h1 : 2*s<shapeDeficit μ d 1 := by
    by_contra! H
    have H₁ := H' 1 ⟨zero_le_one,le_rfl⟩ H
    exact (lt_irrefl 1) H₁.1.2
  have hg := deficit_width_additive_growth μ hμ d s (C/A) hs (by positivity) h0 h1
    (fun x hx hxi=>(H' x hx.1 hx.2).2)
  have H := Hscale d hd T hTpos
  have H₁ : L*T*deficitWidth μ d s≤(W:ℝ) := H.2.2.2.1
  have H₂ : (W:ℝ)≤C₃*A^2 := H.2.2.1
  have hh : c*deficitWidth μ d s≤2*s/(C/A) := by
    have h := H₁.trans H₂
    have h' : deficitWidth μ d s≤C₃*A^2/(L*T) :=
      (le_div_iff₀ (by positivity : 0<L*T)).2 (by simpa [mul_comm] using h)
    have H' := mul_le_mul_of_nonneg_left h' hc.le
    unfold c s at H' ⊢
    convert H' using 1 <;> field_simp
  change (1+c)*deficitWidth μ d s≤deficitWidth μ d (2*s)
  rw [add_mul,one_mul]
  linarith only [hg,hh]

#print axioms uniform_deficit_width_growth_compact
end KpzJumpAudit.FiniteLPP
