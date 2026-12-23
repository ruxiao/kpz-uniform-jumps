import JumpTerminalFamily
import JumpCompactPreferredLower
noncomputable section
open MeasureTheory Set LPP.Stationary LPP.Directional LPP.Shape
namespace KpzJumpAudit.FiniteLPP

theorem stationary_preferred_lower_bounded (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : LPP.ConditionB μ) (D : ℝ) (hD : 0≤D) :
    ∃ γ : ℝ,0<γ ∧ ∀ d : ℝ,|LPP.Landscape.intercept (simplex μ) d|+|d|≤D → ∀ {ν : ProbabilityMeasure State},RecoveringLaw (iidLaw μ) ν →
      ∀ (N T t h j : ℕ) (ht : t+h≤N) (hj : h≤ j) (hpad : j+h≤N),h≤ T → ∀ z : ℝ,0≤z →
        let b := LPP.Landscape.intercept (simplex μ) d
        let A := timeScale T (μ : Measure ℝᵒᵈ) b d
        let a := terminalSeg N t h j ht hj hpad (preferredY h (μ : Measure ℝᵒᵈ) b d)
        (ν : Measure State).real {s | Seg.score a (fromStationary N s) b d≤ -z*A}≤
          Real.exp (1/2)*Real.exp (-γ*z) := by
  letI hd : IsProbabilityMeasure (μ : Measure ℝᵒᵈ) := inferInstanceAs (IsProbabilityMeasure μ)
  obtain ⟨γ,hγ,H⟩ := conditionB_preferred_lower_at_scale_bounded μ hμ D hD
  refine ⟨γ,hγ,?_⟩
  intro d hd' ν hν N T t h j ht hj hpad hh z hz
  let b := LPP.Landscape.intercept (simplex μ) d
  let A := timeScale T (μ : Measure ℝᵒᵈ) b d
  let y := preferredY h (μ : Measure ℝᵒᵈ) b d
  let a := terminalSeg N t h j ht hj hpad y
  let E : Set (Site h → ℝᵒᵈ) := {ω | endpointScore y ω b d≤ -z*A}
  have hmE : MeasurableSet E := measurableSet_le (endpoint_score_measurable y b d) measurable_const
  have hpres := (@Seg.env_law N a (μ : Measure ℝᵒᵈ) hd).comp (stationary_site_law N μ hν)
  have hset : {s | Seg.score a (fromStationary N s) b d≤ -z*A}=
    (Seg.env a ∘ fromStationary N) ⁻¹' E := rfl
  change (ν : Measure State).real {s | Seg.score a (fromStationary N s) b d≤ -z*A}≤_
  rw [hset,hpres.measureReal_preimage hmE.nullMeasurableSet]
  exact H d hd' T h hh z hz


#print axioms stationary_preferred_lower_bounded
end KpzJumpAudit.FiniteLPP
