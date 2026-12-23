import JumpDirectionalBarrier

noncomputable section
open MeasureTheory Set Real
open scoped ENNReal
namespace KpzJumpAudit.FiniteLPP
open LPP.Stationary LPP.Directional LPP.Shape

/-- Actual stationary law at a fixed slope; the increment oscillation
on each input antidiagonal has the required stretched-exponential
barrier bound uniformly over sites and admissible scales. This is the
input-field half of §14.2, not yet optimizer confinement. -/
theorem conditionB_stationary_input_barrier (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : LPP.ConditionB μ) (d D ε : ℝ) (hD : 0<D) (hε : 0<ε) :
    ∃ (ν : ProbabilityMeasure State) (c C : ℝ),0<c ∧ 0<C ∧
      RecoveringLaw (iidLaw μ) ν ∧
      (∀ v, Integrable (fromZero v) (ν : Measure State)) ∧
      (∀ x y : LPP.Site, (∫ s,increment s x y ∂(ν : Measure State)) =
        label μ d*(y-x).1 + price μ (label μ d)*(y-x).2) ∧
      (∀ᵐ s ∂(ν : Measure State), DirectedState μ (label μ d) s) ∧
      ∀ (x : LPP.Site) (w : ℕ) (A z : ℝ),0<w → √(w:ℝ)≤D*A → 1≤z →
        (ν : Measure State).real
          (directionalBarrierEvent (label μ d) (price μ (label μ d)) x (1,-1) w A ε z)
          ≤ C*exp (-c*√z) := by
  let a := label μ d
  obtain ⟨B,hB,hfield⟩ := directional_field hμ (mean_lt_label hμ d) le_rfl
  obtain ⟨ν,field,hν,hh,hi,he,hs,hcontact,hrep,hmax⟩ := hfield a (by simp [a])
  obtain ⟨c,C,hc,hC,hbar⟩ := directional_barrier_of_moments a (price μ a) (1,-1) B D ε hB hD hε
    (fun x r hr k => hmax x (1,-1) (Or.inr (Or.inr rfl)) r hr k)
  exact ⟨ν,c,C,hc,hC,hν,hi,he,hs,hbar⟩

#print axioms conditionB_stationary_input_barrier
end KpzJumpAudit.FiniteLPP
