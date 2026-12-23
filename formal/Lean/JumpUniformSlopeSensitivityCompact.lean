import JumpUniformCompactAllLoss
import JumpCompactNearContacts
import JumpSlopeSensitivityRight
import JumpSlopeSensitivityLeft

noncomputable section
open Classical MeasureTheory Set Real LPP.Shape LPP.Landscape
namespace KpzJumpAudit.FiniteLPP

/-- Uniform (17.2) for the actual fixed Uniform law, on an arbitrary
compact finite-slope interval. This includes the enlargement of that
interval before choosing all probability and scale constants. -/
theorem uniform_slope_sensitivity_compact (a e : ℝ) (hae : a≤e) :
    ∃ T₀ : ℕ, ∃ C : ℝ,0<C ∧
      ∀ d∈Icc a e,∀ T : ℕ,T₀≤T →
        let μ := LPP.uniformWeights
        let b := intercept (simplex μ) d
        let A := timeScale T (μ:Measure ℝᵒᵈ) b d
        ∀ x∈Icc (0:ℝ) 1,shapeDeficit μ d x≤2*(A/T) →
          x∈Ioo (0:ℝ) 1 ∧ |deriv (simplex μ) x-d|≤C/A := by
  let μ := LPP.uniformWeights
  let hμ := LPP.uniform_conditionB
  obtain ⟨a',e',η,ha',he',hη,Hnear⟩ := compact_near_contact_slopes μ hμ a e hae
  have hae' : a'≤e' := ha'.trans (hae.trans he')
  obtain ⟨r,hr,C₁,C₂,C₃,L,U,hC₁,hC₂,hC₃,hL,hU,HC,HL⟩ := uniform_all_scales_and_loss_compact a' e' hae'
  obtain ⟨T₁,p,hp,HP⟩ := HL 10 (by norm_num)
  let p' := min p 1
  have hp' : 0<p' := lt_min hp (by norm_num)
  have hp'1 : p'≤1 := min_le_right _ _
  let C := 4*C₂*U*(1/(p'/2)+6/(p'/2)^2)
  have hC : 0<C := by unfold C;positivity
  let T₀ := T₁+⌈8*C₂/η^2⌉₊+1
  refine ⟨T₀,C,hC,?_⟩
  intro d hd T hT
  dsimp only
  intro x hx hxlow
  let b := intercept (simplex μ) d
  let K := (r:ℝ)^4
  let A := timeScale T (μ:Measure ℝᵒᵈ) b d
  let W := timeWidth T (μ:Measure ℝᵒᵈ) b d K
  have hTpos : 0<T := by unfold T₀ at hT;omega
  have hTr : 0<(T:ℝ) := by exact_mod_cast hTpos
  have hT1 : (1:ℝ)≤T := by exact_mod_cast hTpos
  have hA : 0<A := (by norm_num : (0:ℝ)<1).trans_le (timeScale_ge_one T _ b d)
  have hd' : d∈Icc a' e' := ⟨ha'.trans hd.1,hd.2.trans he'⟩
  have hrev := (HC d hd' T hTpos).2.1
  change A^2≤C₂*W at hrev
  have hW : W≤T+1 := by
    unfold W timeWidth timeBand
    exact (Finset.card_filter_le _ _).trans_eq (by simp)
  have hW' : (W:ℝ)≤2*(T:ℝ) := by
    have H : (W:ℝ)≤(T:ℝ)+1 := by exact_mod_cast hW
    linarith
  have hTη : 8*C₂≤η^2*T := by
    have H : 8*C₂/η^2≤(T:ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈8*C₂/η^2⌉₊≤T by unfold T₀ at hT;omega))
    have hh := (div_le_iff₀ (sq_pos_of_pos hη)).mp H
    nlinarith only [hh]
  have hAη : 2*(A/T)≤η := by
    rw [←mul_div_assoc]
    apply (div_le_iff₀ hTr).2
    by_contra! hc
    have hsq := sq_lt_sq' (show -(2*A)<η*T by nlinarith only [hA,mul_pos hη hTr]) hc
    have H₁ := mul_le_mul_of_nonneg_left hW' hC₂.le
    have H₂ := mul_le_mul_of_nonneg_right hTη hTr.le
    nlinarith only [hsq,hrev,H₁,H₂]
  obtain ⟨hxI,hderiv⟩ := Hnear d hd x hx (hxlow.trans hAη)
  let d' := (d+deriv (simplex μ) x)/2
  have hmid : d'∈Icc a' e' := by unfold d';constructor <;> linarith only [hd'.1,hd'.2,hderiv.1,hderiv.2]
  have hscale := HC d' hmid T hTpos
  obtain ⟨M,HM⟩ := HP d hd' T (by unfold T₀ at hT;omega)
  let N := M+W+M+T
  have hN : T≤N := by unfold N;omega
  have hi : M+T≤N := by unfold N;omega
  have hpad : M+W+M≤N := by unfold N;omega
  have hfull : ∃ N i : ℕ,T≤N ∧ i+T≤N ∧
    p'≤(Measure.infinitePi (fun _ : Site N=>(μ:Measure ℝᵒᵈ))).real
      (segEvent N (middleWindowPred 0 T i W false) b d (-10*A))ᶜ :=
    ⟨N,M,hN,hi,(min_le_left p 1).trans (HM N M le_rfl hpad)⟩
  refine ⟨hxI,?_⟩
  apply (le_div_iff₀ hA).2
  rcases lt_trichotomy (deriv (simplex μ) x) d with h|h|h
  · rw [abs_of_neg (sub_neg.mpr h),neg_sub]
    exact actual_slope_sensitivity_right μ hμ d x hxI h T r hTpos hr C₂ U p' hC₂ hU hp' hp'1
      hxlow hscale.2.1 hscale.2.2.2.2 hfull
  · rw [h,sub_self,abs_zero,zero_mul]
    exact hC.le
  · rw [abs_of_pos (sub_pos.mpr h)]
    exact actual_slope_sensitivity_left μ hμ d x hxI h T r hTpos hr C₂ U p' hC₂ hU hp' hp'1
      hxlow hscale.2.1 hscale.2.2.2.2 hfull

#print axioms uniform_slope_sensitivity_compact
end KpzJumpAudit.FiniteLPP
