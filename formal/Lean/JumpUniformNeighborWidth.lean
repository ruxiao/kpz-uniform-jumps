import JumpUniformNeighborWidthShared
import JumpUniformCompactAllLossStrip

noncomputable section
open Classical MeasureTheory Set LPP.Shape LPP.Landscape
namespace KpzJumpAudit.FiniteLPP

theorem uniform_neighbor_width_comparison (a e : ℝ) (hae : a≤e) :
    ∃ r : ℕ,10≤r ∧ ∃ T₀ : ℕ,∃ c B₁ B₂ : ℝ,0<c ∧ 0<B₁ ∧ 0<B₂ ∧
      ∀ d∈Icc a e,∀ f : ℝ,∀ T : ℕ,T₀≤T→
        let μ := LPP.uniformWeights
        let W := fun d=>(timeWidth T (μ:Measure ℝᵒᵈ) (intercept (simplex μ) d) d ((r:ℝ)^4):ℝ)
        |uniformContact f-uniformContact d|≤c*W d/T→B₁*W d≤W f ∧ W f≤B₂*W d := by
  let μ := LPP.uniformWeights
  obtain ⟨a',e',ε,ha',he',hε,Hnear⟩ := compact_near_contact_slopes μ LPP.uniform_conditionB a e hae
  have ha'e' := ha'.trans (hae.trans he')
  obtain ⟨r,hr,_,C₁,C₂,C₃,L,U,hC₁,hC₂,hC₃,hL,hU,Hscale,_⟩ :=
    uniform_all_scales_loss_strip_compact a' e' ha'e'
  obtain ⟨T₀,c,B₁,B₂,C,hc,hB₁,hB₂,hC,H⟩ :=
    uniform_neighbor_width_on_scales a e a' e' ε hae ha' he' hε Hnear r C₂ C₃ L U hC₂ hC₃ hL hU
      (fun d hd T hT => (Hscale d hd T hT).2)
  exact ⟨r,hr,T₀,c,B₁,B₂,hc,hB₁,hB₂,fun d hd f T hT hf=>(H d hd f T hT hf).2⟩

#print axioms uniform_neighbor_width_comparison
end KpzJumpAudit.FiniteLPP
