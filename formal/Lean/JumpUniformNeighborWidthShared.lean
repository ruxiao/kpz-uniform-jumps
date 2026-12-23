import JumpNeighborRatio
import JumpNeighborContactBasic
import JumpCompactLevelSmall
import JumpUniformContactRadius
import JumpNeighborAmplitudeActual
import JumpCompactNearContacts

set_option maxHeartbeats 1600000
noncomputable section
open Classical MeasureTheory Set LPP.Shape LPP.Landscape
namespace KpzJumpAudit.FiniteLPP

/-- Actual two-sided width comparison on nearby contacts, using one
common scale chosen on an enlarged compact interval BEFORE the
radius and sensitivity constants are fixed. -/
theorem uniform_neighbor_width_on_scales (a e a' e' ε : ℝ) (hae : a≤e)
    (ha' : a'≤a) (he' : e≤e') (hε : 0<ε)
    (Hnear : ∀ d∈Icc a e,∀ x∈Icc (0:ℝ) 1,
      shapeDeficit LPP.uniformWeights d x≤ε →
      x∈Ioo (0:ℝ) 1 ∧ deriv (simplex LPP.uniformWeights) x∈Icc a' e')
    (r : ℕ) (C₂ C₃ L U : ℝ) (hC₂ : 0<C₂) (hC₃ : 0<C₃) (hL : 0<L) (hU : 0<U)
    (Hscale : ∀ d∈Icc a' e',∀ T : ℕ,0<T →
      let μ := LPP.uniformWeights
      let b := intercept (simplex μ) d
      let A := timeScale T (μ:Measure ℝᵒᵈ) b d
      let W := (timeWidth T (μ:Measure ℝᵒᵈ) b d ((r:ℝ)^4):ℝ)
      A^2≤C₂*W ∧ W≤C₃*A^2 ∧ L*T*deficitWidth μ d (A/T)≤W ∧ W≤U*T*deficitWidth μ d (A/T)) :
    ∃ T₀ : ℕ,∃ c B₁ B₂ C : ℝ,0<c ∧ 0<B₁ ∧ 0<B₂ ∧ 0<C ∧
      ∀ d∈Icc a e,∀ f : ℝ,∀ T : ℕ,T₀≤T→
        let μ := LPP.uniformWeights
        let A := timeScale T (μ:Measure ℝᵒᵈ) (intercept (simplex μ) d) d
        let W := fun d=>(timeWidth T (μ:Measure ℝᵒᵈ) (intercept (simplex μ) d) d ((r:ℝ)^4):ℝ)
        |uniformContact f-uniformContact d|≤c*W d/T→
        |f-d|≤C/A ∧ B₁*W d≤W f ∧ W f≤B₂*W d := by
  let μ := LPP.uniformWeights
  have ha'e' := ha'.trans (hae.trans he')
  obtain ⟨T₁,c,C,hc,hC,Hrad⟩ := uniform_contact_radius_compact a' e' ha'e' r C₃ hC₃
    (fun d hd T hT=>(Hscale d hd T hT).2.1)
  obtain ⟨T₂,hT₂,Hsmall⟩ := uniform_level_small r C₂ ε hC₂ hε
  let D := 1+C*C₃*(1/L+c)
  let k := min 1 (L/(U*C₂*C₃)/D)
  have hk : 0<k := by unfold k D;positivity
  refine ⟨max T₁ T₂,c,k^2/(C₂*C₃),max 1 (C₂*C₃/k^2),C,hc,by positivity,by positivity,hC,?_⟩
  intro d hd f T hT
  dsimp only
  let A := fun d=>timeScale T (μ:Measure ℝᵒᵈ) (intercept (simplex μ) d) d
  let W := fun d=>(timeWidth T (μ:Measure ℝᵒᵈ) (intercept (simplex μ) d) d ((r:ℝ)^4):ℝ)
  let v := uniformContact
  intro hnear
  change |v f-v d|≤c*W d/T at hnear
  have hd' : d∈Icc a' e' := ⟨ha'.trans hd.1,hd.2.trans he'⟩
  have hTpos : 0<T := hT₂.trans_le ((le_max_right _ _).trans hT)
  have hTr : 0<(T:ℝ) := by exact_mod_cast hTpos
  have hA (d:ℝ):0<A d := zero_lt_one.trans_le (timeScale_ge_one T _ _ _)
  have hdS := Hscale d hd' T hTpos
  have hWd : 0<W d := pos_of_mul_pos_right ((sq_pos_of_pos (hA d)).trans_le hdS.1) hC₂.le
  have hnear₂ : |v f-v d|≤2*c*W d/T := hnear.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith : c≤2*c) hWd.le) hTr.le)
  have H₁ := Hrad d hd' T ((le_max_left _ _).trans hT) (v f) hnear₂
  have H₂ := Hsmall T ((le_max_right _ _).trans hT) d hdS.1
  have hf' : f∈Icc a' e' := by
    have hh := Hnear d hd (v f) (uniformContact_spec f).1 (H₁.2.1.trans H₂.le)
    simpa only [v,uniform_contact_deriv,A] using hh.2
  have hfS := Hscale f hf' T hTpos
  have hWf : 0<W f := pos_of_mul_pos_right ((sq_pos_of_pos (hA f)).trans_le hfS.1) hC₂.le
  have hslope : |f-d|≤C/A d := by simpa only [v,uniform_contact_deriv,A] using H₁.2.2
  have Hpair : ∀ g∈({d,f}:Set ℝ), (A g)^2≤C₂*W g ∧ W g≤C₃*(A g)^2 ∧
      L*T*deficitWidth μ g (A g/T)≤W g ∧ W g≤U*T*deficitWidth μ g (A g/T) := by
    intro g hg
    rcases Set.mem_insert_iff.mp hg with h|h
    · subst g;exact hdS
    · have hh : g=f := Set.mem_singleton_iff.mp h
      subst g;exact hfS
  have Hpair' : ∀ g∈({f,d}:Set ℝ), (A g)^2≤C₂*W g ∧ W g≤C₃*(A g)^2 ∧
      L*T*deficitWidth μ g (A g/T)≤W g ∧ W g≤U*T*deficitWidth μ g (A g/T) := by
    intro g hg
    apply Hpair g
    simpa only [Set.mem_insert_iff,Set.mem_singleton_iff,or_comm] using hg
  have hlo : k*A d≤A f := uniform_neighbor_amplitude_lower d f T r hTpos L U C₂ C₃ c C hL hU hC₂ hC₃ hc hC Hpair hnear hslope
  have hhi (hW:W d≤W f):k*A f≤A d := by
    have hnear' : |v d-v f|≤c*W f/T := by
      rw [abs_sub_comm]
      exact hnear.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hW hc.le) hTr.le)
    have hnear₂' : |v d-v f|≤2*c*W f/T := hnear'.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith : c≤2*c) hWf.le) hTr.le)
    have H' := Hrad f hf' T ((le_max_left _ _).trans hT) (v d) hnear₂'
    have hslope' : |d-f|≤C/A f := by simpa only [v,uniform_contact_deriv,A] using H'.2.2
    exact uniform_neighbor_amplitude_lower f d T r hTpos L U C₂ C₃ c C hL hU hC₂ hC₃ hc hC Hpair' hnear' hslope'
  refine ⟨hslope,?_⟩
  exact KpzJumpAudit.neighbor_width_ratio (A d) (A f) (W d) (W f) C₂ C₃ k (hA d) (hA f) hC₂ hC₃ hk
    hdS.1 hfS.1 hdS.2.1 hfS.2.1 hlo hhi

#print axioms uniform_neighbor_width_on_scales
end KpzJumpAudit.FiniteLPP
