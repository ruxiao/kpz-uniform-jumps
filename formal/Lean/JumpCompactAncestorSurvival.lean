import JumpCompactAncestorCountTail
import JumpCompactSurvivalFromTail

noncomputable section
open Classical MeasureTheory Set Real LPP.Shape LPP.Landscape
namespace KpzJumpAudit.FiniteLPP

/-- Actual compact-uniform upper inverse-width bound, with common
strip scale and uniform anchored moments of the initial profile.
Constants fixed before slope and initial law. -/
theorem uniform_ancestor_survival_upper_compact (a e : ℝ) (hae:a≤e) (B : ℝ) (hB : 0<B) :
    ∃ r : ℕ,10≤r ∧ ∃ C : ℝ,0<C ∧
      ∀ d∈Icc a e,∀ (ρ : Measure AncInput) [IsProbabilityMeasure ρ],
      (∀ a : ℤ,MeasurePreserving (inputShift a) ρ ρ) →
      (∀ r : ℝ,1≤r→∀ k : ℕ,0<k→
        eLpNorm (fun s : AncInput=>s k) (ENNReal.ofReal r) ρ≤ENNReal.ofReal (B*r*√(k:ℝ))) →
      let μ := LPP.uniformWeights
      let b := intercept (simplex μ) d
      let K := (r:ℝ)^4
      ∀ n : ℕ,0<n→(timeWidth n (μ:Measure ℝᵒᵈ) b d K:ℝ)*iidSurvivalRate μ ρ b d n≤C := by
  obtain ⟨r,hr,HS,C₁,C₂,C₃,L,U,hC₁,hC₂,hC₃,hL,hU,Hscale,Hloss⟩ :=
    uniform_all_scales_loss_strip_compact a e hae
  obtain ⟨L₀,Q,hQ,hL₀,γ,C,δ,hγ,hC,hδ,hδ',HT⟩ :=
    uniform_ancestor_count_tail_compact a e hae r hr HS C₁ C₂ C₃ L U hC₁ hC₂ hC₃ hL hU Hscale Hloss B hB
  obtain ⟨K,hK,HK⟩ := survival_upper_from_count_tail_uniform γ C δ hγ hC.le hδ hδ' Q L₀ hQ hL₀
  refine ⟨r,hr,K,hK,?_⟩
  intro d hd ρ hρprob hρ hX
  let μ := LPP.uniformWeights
  let b := intercept (simplex μ) d
  let W := fun n=>timeWidth n (μ:Measure ℝᵒᵈ) b d ((r:ℝ)^4)
  exact HK μ ρ hρ b d W (HT d hd ρ hρ hX)

#print axioms uniform_ancestor_survival_upper_compact
end KpzJumpAudit.FiniteLPP
