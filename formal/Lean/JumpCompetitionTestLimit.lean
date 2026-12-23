import JumpReachablePassage
import JumpTerminalDecorrelation

noncomputable section
open Classical MeasureTheory Set Filter Topology LPP LPP.Landscape LPP.LowerTail LPP.Directional LPP.Shape
namespace KpzJumpAudit

def coneMargin (p : ℝ) (r u : ℤ) (z : ℕ→Site) (n : ℕ) (ρ : Reach r u→ℝ) : ℝ :=
  p + (passageTo (liftReach r u ρ) (rightSource r u) (z n)-
       passageTo (liftReach r u ρ) 0 (z n))

theorem coneMargin_measurable (p : ℝ) (r u : ℤ) (z : ℕ→Site) (n : ℕ) :
    Measurable (coneMargin p r u z n) :=
  measurable_const.add (((passageTo_measurable (rightSource r u) (z n)).sub
    (passageTo_measurable 0 (z n))).comp (liftReach_measurable r u))

theorem coneMargin_test_limit (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (p : ℝ) (r u : ℤ) (hr : 0≤r) (hu : 0≤u) (z : ℕ→Site) (v : ℝ) (hz : InDirection v z)
    (B : BusemannField) (hB : BusemannLimit μ v B)
    (hno : (iid μ) {ω | p-B ω 0 (rightSource r u)=0}=0) :
    TendstoInMeasure (iid μ) (fun n ω=>positiveTest (coneMargin p r u z n (reachOutput p r u hr hu ω)))
      atTop (fun ω=>eventuallyPositiveLimit (coneMargin p r u z) (reachOutput p r u hr hu ω)) := by
  apply transfer_stabilization μ p r u hr hu _ (coneMargin_measurable p r u z)
  have hnz : ∀ᵐ ω ∂iid μ,p-B ω 0 (rightSource r u)≠0 := by
    rw [ae_iff]
    simpa using hno
  filter_upwards [hB,hnz] with ω hw hne
  have h := (tendsto_const_nhds (x:=p)).sub (hw 0 (rightSource r u) z hz)
  have hcone : Tendsto (fun n=>coneMargin p r u z n (restrictReach r u ω)) atTop
        (𝓝 (p-B ω 0 (rightSource r u))) := by
    apply h.congr
    intro n
    unfold coneMargin
    rw [restrictReach_passage r u ω (rightSource r u) (z n) (Or.inr le_rfl),
      restrictReach_passage r u ω 0 (z n) (Or.inl le_rfl)]
    ring
  rcases lt_or_gt_of_ne hne with hl|hl
  · obtain ⟨N,hN⟩ := eventually_atTop.mp (hcone.eventually (eventually_lt_nhds hl))
    exact ⟨N,fun n hn=>by simp [positiveTest,not_lt_of_ge (hN n hn).le,not_lt_of_ge (hN N le_rfl).le]⟩
  · obtain ⟨N,hN⟩ := eventually_atTop.mp (hcone.eventually (eventually_gt_nhds hl))
    exact ⟨N,fun n hn=>by simp [positiveTest,hN n hn,hN N le_rfl]⟩

/-- The positive-margin right-hand contribution in the actual coherent
coupling tends to zero for Lebesgue-a.e. price. No external independence
of the finite margin and the terminal update is assumed. -/
theorem uniform_competition_right_term {I : Type*} [Fintype I] [Nonempty I]
    (r u : ℤ) (hr : 0≤r) (hu : 0≤u) (z : ℕ→Site) (v : ℝ) (hv : v∈Ioo (0:ℝ) 1)
    (hz : InDirection v z) (a : I→Site) (basePrice : I→ℝ) (slopePrice : I→ℝ) :
    ∀ᵐ p : ℝ ∂volume,
    Tendsto (fun n=>∫ ω,
        positiveTest (coneMargin p r u z n (reachOutput p r u hr hu ω))*
          (finitePricedMax a (fun i=>basePrice i+p*slopePrice i) ω (z n)-
           finitePricedMax a (fun i=>basePrice i+p*slopePrice i) ω (z n-(0,1))-
           price uniformWeights (label uniformWeights (deriv (simplex uniformWeights) v))) ∂iid uniformWeights)
      atTop (𝓝 0) := by
  obtain ⟨B,hmB,hB,_⟩ := uniform_terminal_max_L1.{0} v hv
  let X (ω : Site→ℝ) := -B ω 0 (rightSource r u)
  have hX : Measurable X := ((measurable_pi_apply (rightSource r u)).comp
    ((measurable_pi_apply (0:Site)).comp hmB)).neg
  filter_upwards [ae_price_no_tie (P:=iid uniformWeights) X hX] with p hp
  have hno : (iid uniformWeights) {ω | p-B ω 0 (rightSource r u)=0}=0 := by
    simpa [X,sub_eq_add_neg] using hp
  apply uniform_terminal_decorr v hv a (fun i=>basePrice i+p*slopePrice i) z hz _
    (fun ω=>eventuallyPositiveLimit (coneMargin p r u z) (reachOutput p r u hr hu ω))
    (fun n=>positiveTest_measurable.comp
      ((coneMargin_measurable p r u z n).comp (reachOutput_measurable p r u hr hu)))
    ((eventuallyPositiveLimit_measurable _ (coneMargin_measurable p r u z)).comp
      (reachOutput_measurable p r u hr hu)) (C:=1) zero_le_one
    (fun _ _=>positiveTest_abs_le _) (fun _=>eventuallyPositiveLimit_abs_le _ _)
  exact coneMargin_test_limit uniformWeights p r u hr hu z v hz B hB hno

#print axioms coneMargin_test_limit
#print axioms uniform_competition_right_term
end KpzJumpAudit
