import JumpActualWindowBellman
noncomputable section
open MeasureTheory LPP.Stationary
namespace KpzJumpAudit.FiniteLPP

/-- The finite rectangle used in the window and BKR estimates consists
of distinct weights from the original iid environment. -/
theorem actualRect_preserving (N : ℕ) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    MeasurePreserving (actualRect N) (LPP.iid μ)
      (Measure.infinitePi (fun _ : Site N => (μ : Measure ℝᵒᵈ))) := by
  exact ⟨Measurable.of_eval fun _ => measurable_pi_apply _,
      Measure.map_infinitePi_infinitePi_of_inj reversedSite_injective⟩

#print axioms actualRect_preserving
end KpzJumpAudit.FiniteLPP
