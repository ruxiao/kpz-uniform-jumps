import JumpUniformScaleJointAll
import JumpTimeRatioAlgebra

noncomputable section
open MeasureTheory Set LPP.Shape LPP.Landscape
namespace KpzJumpAudit.FiniteLPP

theorem deficitWidth_mono (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : LPP.ConditionB μ) (d a b : ℝ) (ha : 0≤a) (hab : a≤b) :
    deficitWidth μ d a≤deficitWidth μ d b := by
  apply deficitWidth_le μ hμ d a _ ha
  intro x hx y hy
  exact distance_le_deficitWidth μ d b x y ⟨hx.1,hx.2.trans hab⟩ ⟨hy.1,hy.2.trans hab⟩

theorem deficitWidth_compare (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : LPP.ConditionB μ) (d a b : ℝ) (ha : 0<a) (hb : 0<b) :
    deficitWidth μ d b ≤ max 1 (b/a)*deficitWidth μ d a := by
  by_cases h : b≤a
  · rw [max_eq_left ((div_le_iff₀ ha).2 (by simpa using h)),one_mul]
    exact deficitWidth_mono μ hμ d b a hb.le h
  · have h' : 1≤b/a := (le_div_iff₀ ha).2 (by simpa using le_of_not_ge h)
    rw [max_eq_right h']
    have H := deficitWidth_contract μ hμ d a (b/a) ha.le h'
    convert H using 2
    field_simp

/-- Consequence of the actual joint scale comparison, at this fixed v. -/
theorem uniform_scale_time_ratio (v : ℝ) (hv : v∈Ioo (0:ℝ) 1) :
    ∃ r : ℕ,10≤r ∧ ∃ D E : ℝ,0<D ∧ 0<E ∧
      let d := deriv (simplex LPP.uniformWeights) v
      let b := intercept (simplex LPP.uniformWeights) d
      let K := (r:ℝ)^4
      ∀ h T : ℕ,0<h → h≤T →
        let A := fun n=>timeScale n (LPP.uniformWeights:Measure ℝᵒᵈ) b d
        let W := fun n=>(timeWidth n (LPP.uniformWeights:Measure ℝᵒᵈ) b d K:ℝ)
        W T ≤ D*(T:ℝ)/h*W h ∧ A T≤E*Real.sqrt ((T:ℝ)/h)*A h := by
  obtain ⟨r,hr,hs,C₁,C₂,C₃,L,U,hC₁,hC₂,hC₃,hL,hU,H⟩ := uniform_all_scales v hv
  obtain ⟨D,hD,HD⟩ := KpzJumpAudit.width_ratio_algebra (U/L) (C₂*C₃) (by positivity) (by positivity)
  refine ⟨r,hr,D,Real.sqrt (C₂*C₃*D),hD,by positivity,?_⟩
  dsimp only
  intro h T hh hHT
  let μ := LPP.uniformWeights
  let d := deriv (simplex μ) v
  let b := intercept (simplex μ) d
  let K := (r:ℝ)^4
  let A := fun n=>timeScale n (μ:Measure ℝᵒᵈ) b d
  let W := fun n=>(timeWidth n (μ:Measure ℝᵒᵈ) b d K:ℝ)
  have hT : 0<T := hh.trans_le hHT
  have hh' : (0:ℝ)<h := by exact_mod_cast hh
  have hT' : (0:ℝ)<T := by exact_mod_cast hT
  have hAh : 0<A h := (by norm_num : (0:ℝ)<1).trans_le (timeScale_ge_one h _ b d)
  have hAT : 0<A T := (by norm_num : (0:ℝ)<1).trans_le (timeScale_ge_one T _ b d)
  obtain ⟨_,h2,h3,hLh,hUh⟩ := H h hh
  obtain ⟨_,HT2,_,hLT,hUT⟩ := H T hT
  change (A h)^2≤C₂*W h at h2
  change W h≤C₃*(A h)^2 at h3
  change (A T)^2≤C₂*W T at HT2
  change L*h*deficitWidth μ d (A h/h)≤W h at hLh
  change W T≤U*T*deficitWidth μ d (A T/T) at hUT
  have hWh : 0<W h := pos_of_mul_pos_right ((sq_pos_of_pos hAh).trans_le h2) hC₂.le
  have hWT : 0<W T := pos_of_mul_pos_right ((sq_pos_of_pos hAT).trans_le HT2) hC₂.le
  let R := (T:ℝ)/h
  let X := W T/W h
  let Y := A T/A h
  have hR : 1≤R := (le_div_iff₀ hh').2 (by simpa using (show (h:ℝ)≤T by exact_mod_cast hHT))
  have hX : 0<X := div_pos hWT hWh
  have hY : 0≤Y := (div_pos hAT hAh).le
  have hYX : Y^2≤(C₂*C₃)*X := by
    unfold X Y
    rw [div_pow]
    have hA2 := sq_pos_of_pos hAh
    apply (div_le_iff₀ hA2).2
    apply (mul_le_mul_iff_left₀ hWh).mp
    have hleft := mul_le_mul_of_nonneg_right HT2 hWh.le
    have hright := mul_le_mul_of_nonneg_left h3 (show 0≤C₂*W T by positivity)
    calc
      _ ≤ C₂*W T * W h := hleft
      _ ≤ C₂*W T*(C₃*(A h)^2) := hright
      _ = _ := by field_simp <;> ring
  have hφ := deficitWidth_compare μ LPP.uniform_conditionB d (A h/h) (A T/T) (by positivity) (by positivity)
  have hφ' : W T≤U*T*max 1 ((A T/T)/(A h/h))*deficitWidth μ d (A h/h) := by
    exact hUT.trans ((mul_le_mul_of_nonneg_left hφ (show 0≤U*T by positivity)).trans_eq (by ring))
  have hXbound : X≤(U/L)*max R Y := by
    have hfactor : (T:ℝ)*max 1 ((A T/T)/(A h/h)) = (h:ℝ)*max R Y := by
      rw [mul_max_of_nonneg _ _ hT'.le,mul_max_of_nonneg _ _ hh'.le]
      congr 1
      · unfold R;field_simp
      · unfold Y;field_simp
    rw [show U*T*max 1 ((A T/T)/(A h/h))=U*(T*max 1 ((A T/T)/(A h/h))) by ring,hfactor] at hφ'
    have hn : 0≤U/L*max R Y := by positivity
    have H := mul_le_mul_of_nonneg_left hLh hn
    unfold X
    apply (div_le_iff₀ hWh).2
    exact hφ'.trans (by convert H using 1 <;> field_simp <;> ring)
  have hx := HD R X Y hR hX hY hYX hXbound
  have hy := KpzJumpAudit.time_ratio_of_width_ratio (C₂*C₃) D (by positivity) hD R X Y (by linarith) hY hYX hx
  change W T≤D*T/h*W h ∧ A T≤Real.sqrt (C₂*C₃*D)*Real.sqrt (T/h)*A h
  constructor
  · exact ((div_le_iff₀ hWh).1 hx).trans_eq (by unfold R;ring)
  · exact (div_le_iff₀ hAh).1 hy

#print axioms uniform_scale_time_ratio
end KpzJumpAudit.FiniteLPP
