import JumpUniformEndpointShared
import JumpUniformCompactAllLossStrip

noncomputable section
open Classical MeasureTheory Set LPP.Shape LPP.Landscape
namespace KpzJumpAudit.FiniteLPP

theorem uniform_neighbor_endpoint_derivative (a e : ℝ) (hae:a≤e) :
    ∃ r : ℕ,10≤r ∧ ∃ T₀ : ℕ,∃ c K C : ℝ,0<c ∧ 0<K ∧ 0<C ∧
    ∀ d∈Icc a e,∀ T : ℕ,T₀≤T→
      let μ := LPP.uniformWeights
      let b := intercept (simplex μ) d
      let A := timeScale T (μ:Measure ℝᵒᵈ) b d
      let W := (timeWidth T (μ:Measure ℝᵒᵈ) b d ((r:ℝ)^4):ℝ)
      ∀ x, |x-uniformContact d|=c*W/T →
        x∈Ioo (0:ℝ) 1 ∧ K/A≤|deriv (simplex μ) x-d| ∧ |deriv (simplex μ) x-d|≤C/A := by
  obtain ⟨r,hr,_,C₁,C₂,C₃,L,U,hC₁,hC₂,hC₃,hL,hU,Hscale,_⟩ :=
    uniform_all_scales_loss_strip_compact a e hae
  obtain ⟨T₀,c,K,C,hc,_,hK,hC,H⟩ :=
    uniform_neighbor_endpoint_on_scales a e hae r C₁ C₂ C₃ L U 1 hC₁ hC₂ hC₃ hL hU zero_lt_one Hscale
  exact ⟨r,hr,T₀,c,K,C,hc,hK,hC,H⟩

#print axioms uniform_neighbor_endpoint_derivative
end KpzJumpAudit.FiniteLPP
