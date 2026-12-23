import JumpTerminalGood

noncomputable section
open MeasureTheory Set LPP.Stationary LPP.Directional LPP.Shape
namespace KpzJumpAudit.FiniteLPP

theorem normalizedTerminalStrip_measurable (N T : ℕ) (μ : Measure ℝᵒᵈ)
    (b d K κ x0 z : ℝ) : MeasurableSet (normalizedTerminalStrip N T μ b d K κ x0 z) := by
  classical
  unfold normalizedTerminalStrip
  dsimp only
  simp only [ofPred_exists]
  refine MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun p => MeasurableSet.iUnion fun t =>
    MeasurableSet.iUnion fun u => ?_
  let v := (preferredPos T μ b d:ℝ)/T
  let W := timeWidth T μ b d K
  let A := timeScale T μ b d
  let P := t≤Seg.len a ∧ u≤Seg.len a ∧ Seg.endTime a≤T ∧
      x0≤Seg.pathMoving a p v (Seg.len a) ∧ Seg.pathMoving a p v (Seg.len a)≤x0+W
  let F := fun ω : Site N → ℝᵒᵈ => (prefixScore (Seg.env a ω) b d p (Seg.len a)-
    prefixScore (Seg.env a ω) b d p 0)/A+κ*|Seg.pathMoving a p v t-Seg.pathMoving a p v u|/W
  have hF : Measurable F := by
    have hh : Measurable (Seg.env a) := Measurable.of_eval fun _ => measurable_pi_apply _
    exact (((measurable_prefixScore p b d (Seg.len a)).comp hh).sub
      ((measurable_prefixScore p b d 0).comp hh)).div_const _ |>.add measurable_const
  change MeasurableSet {ω | t≤Seg.len a ∧ u≤Seg.len a ∧ Seg.endTime a≤T ∧
      x0≤Seg.pathMoving a p v (Seg.len a) ∧ Seg.pathMoving a p v (Seg.len a)≤x0+W ∧ z<F ω}
  have he : {ω | t≤Seg.len a ∧ u≤Seg.len a ∧ Seg.endTime a≤T ∧
      x0≤Seg.pathMoving a p v (Seg.len a) ∧ Seg.pathMoving a p v (Seg.len a)≤x0+W ∧ z<F ω}=
      (if P then {ω | z<F ω} else ∅) := by
    ext ω
    by_cases hP : P
    · rw [if_pos hP]
      simp only [Set.mem_setOf_eq]
      unfold P at hP
      tauto
    · rw [if_neg hP]
      simp only [Set.mem_setOf_eq,Set.mem_empty_iff_false]
      unfold P at hP
      tauto
  rw [he]
  split
  · exact measurableSet_lt measurable_const hF
  · exact MeasurableSet.empty

theorem terminalStrip_on_stationary (N T : ℕ) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {ν : ProbabilityMeasure State} (hν : RecoveringLaw (iidLaw μ) ν) (b d K κ x0 z : ℝ) :
    (ν : Measure State).real {s | fromStationary N s ∈ normalizedTerminalStrip N T (μ : Measure ℝᵒᵈ) b d K κ x0 z}=
      (Measure.infinitePi (fun _ : Site N => (μ : Measure ℝᵒᵈ))).real
        (normalizedTerminalStrip N T (μ : Measure ℝᵒᵈ) b d K κ x0 z) := by
  exact (stationary_site_law N μ hν).measureReal_preimage
    (normalizedTerminalStrip_measurable N T (μ : Measure ℝᵒᵈ) b d K κ x0 z).nullMeasurableSet

#print axioms normalizedTerminalStrip_measurable
#print axioms terminalStrip_on_stationary
end KpzJumpAudit.FiniteLPP
