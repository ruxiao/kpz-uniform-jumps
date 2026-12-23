import JumpDeficitWidthContactLimit
import JumpUniformSublevelGrowth

noncomputable section
open Classical MeasureTheory Set Real LPP.Shape LPP.Landscape
namespace KpzJumpAudit.FiniteLPP

/-- On the actual fixed Uniform law, every finite slope has a unique
contact. This uses the compact-uniform derivative comparison and
sublevel growth, not a curvature or strict-concavity assumption. -/
theorem uniform_contact_unique (d : ℝ) :
    ∃! x : ℝ,x∈Icc (0:ℝ) 1 ∧ shapeDeficit LPP.uniformWeights d x=0 := by
  let μ := LPP.uniformWeights
  let hμ := LPP.uniform_conditionB
  obtain ⟨x,hx,hx0⟩ := deficit_contact μ hμ d
  refine ⟨x,⟨hx,hx0⟩,?_⟩
  intro y hy
  by_contra! hne
  let w₀ := deficitWidth μ d 0
  have hw₀ : 0<w₀ := (abs_pos.mpr (sub_ne_zero.mpr hne)).trans_le
    (distance_le_deficitWidth μ d 0 y x ⟨hy.1,hy.2.le⟩ ⟨hx,hx0.le⟩)
  obtain ⟨T₀,c,hc,HG⟩ := uniform_deficit_width_growth_compact d d le_rfl
  let ε := c*w₀/4
  have hε : 0<ε := by unfold ε;positivity
  obtain ⟨τ,hτ,Hτ⟩ := deficitWidth_contact_upper μ hμ d ε hε
  obtain ⟨r,hr,C₁,C₂,C₃,L,U,hC₁,hC₂,hC₃,hL,hU,Hscale,_⟩ := uniform_all_scales_and_loss_compact d d le_rfl
  let T := T₀+⌈8*C₂/τ^2⌉₊+1
  let b := intercept (simplex μ) d
  let A := timeScale T (μ:Measure ℝᵒᵈ) b d
  let W := timeWidth T (μ:Measure ℝᵒᵈ) b d ((r:ℝ)^4)
  let s := A/T
  have hT : 0<T := by unfold T;omega
  have hTr : 0<(T:ℝ) := by exact_mod_cast hT
  have hA : 0<A := (by norm_num : (0:ℝ)<1).trans_le (timeScale_ge_one T _ b d)
  have hs : 0<s := by unfold s;positivity
  have hrev : A^2≤C₂*W := (Hscale d ⟨le_rfl,le_rfl⟩ T hT).2.1
  have hW : W≤T+1 := by
    unfold W timeWidth timeBand
    exact (Finset.card_filter_le _ _).trans_eq (by simp)
  have hW' : (W:ℝ)≤2*(T:ℝ) := by
    have H : (W:ℝ)≤(T:ℝ)+1 := by exact_mod_cast hW
    have hT1 : (1:ℝ)≤T := by exact_mod_cast hT
    linarith
  have hTτ : 8*C₂<τ^2*T := by
    have H : 8*C₂/τ^2<(T:ℝ) :=
      (Nat.le_ceil _).trans_lt (by exact_mod_cast (show ⌈8*C₂/τ^2⌉₊<T by unfold T;omega))
    have hh := (div_lt_iff₀ (sq_pos_of_pos hτ)).mp H
    nlinarith only [hh]
  have hsmall : 2*s<τ := by
    unfold s
    rw [←mul_div_assoc]
    apply (div_lt_iff₀ hTr).2
    by_contra! H
    have hsq : (τ*T)^2≤(2*A)^2 := pow_le_pow_left₀ (by positivity) H 2
    have H₁ := mul_le_mul_of_nonneg_left hW' hC₂.le
    have H₂ := mul_lt_mul_of_pos_right hTτ hTr
    nlinarith only [hsq,hrev,H₁,H₂]
  have hwidth : w₀≤deficitWidth μ d s := deficitWidth_mono μ hμ d 0 s le_rfl hs.le
  have Hgrow := HG d ⟨le_rfl,le_rfl⟩ T (by unfold T;omega)
  change (1+c)*deficitWidth μ d s≤deficitWidth μ d (2*s) at Hgrow
  have Hgrow' := (mul_le_mul_of_nonneg_left hwidth (by positivity : 0≤1+c)).trans Hgrow
  have Hupper := Hτ (2*s) (by positivity) hsmall
  unfold w₀ ε at *
  nlinarith only [Hgrow',Hupper,mul_pos hc hw₀]

#print axioms uniform_contact_unique
end KpzJumpAudit.FiniteLPP
