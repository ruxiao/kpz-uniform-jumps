import JumpUniformAncestorCountTail
import JumpAncestorUpperFromTail

noncomputable section
open Classical MeasureTheory Set Real LPP.Shape LPP.Landscape
namespace KpzJumpAudit.FiniteLPP

/-- Actual fixed-Uniform inverse-width ancestry law, with stationary
increment input satisfying the manuscript's anchored moment condition.
The same r supplies both lower and upper bounds. This closes the
fixed-direction ancestor-count/survival portion of §17.1, not the
process-level KPZ limit or uniformity over compact slopes. -/
theorem uniform_ancestor_survival_inverse_width (v : ℝ) (hv : v∈Ioo (0:ℝ) 1)
    (ρ : Measure AncInput) [IsProbabilityMeasure ρ]
    (hρ : ∀ a : ℤ,MeasurePreserving (inputShift a) ρ ρ)
    (B : ℝ) (hB : 0<B)
    (hX : ∀ r : ℝ,1≤r→∀ k : ℕ,0<k→
      eLpNorm (fun s : AncInput=>s k) (ENNReal.ofReal r) ρ≤ENNReal.ofReal (B*r*√(k:ℝ))) :
    ∃ r : ℕ, ∃ c C : ℝ,0<c ∧ 0<C ∧
      let μ := LPP.uniformWeights
      let d := deriv (simplex μ) v
      let b := intercept (simplex μ) d
      let K := (r:ℝ)^4
      ∀ n : ℕ,0<n→
        c≤(timeWidth n (μ:Measure ℝᵒᵈ) b d K:ℝ)*iidSurvivalRate μ ρ b d n ∧
        (timeWidth n (μ:Measure ℝᵒᵈ) b d K:ℝ)*iidSurvivalRate μ ρ b d n≤C := by
  obtain ⟨r,L,Q,hQ,hL,γ,C,δ,hγ,hC,hδ,hδ',c,hc,HC,HT⟩ :=
    uniform_ancestor_count_tail v hv ρ hρ B hB hX
  let μ := LPP.uniformWeights
  let d := deriv (simplex μ) v
  let b := intercept (simplex μ) d
  let K := (r:ℝ)^4
  let W := fun n=>timeWidth n (μ:Measure ℝᵒᵈ) b d K
  obtain ⟨C',hC',HU⟩ := survival_upper_from_count_tail μ ρ hρ b d W γ C δ hγ hC.le hδ hδ' Q L hQ hL HT
  exact ⟨r,c,C',hc,hC',fun n hn=>⟨HC n hn,HU n hn⟩⟩

#print axioms uniform_ancestor_survival_inverse_width
end KpzJumpAudit.FiniteLPP
