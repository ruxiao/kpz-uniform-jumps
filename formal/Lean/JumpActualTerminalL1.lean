import JumpTerminalMaxL1
import LPP.Shape.EntropyPath
noncomputable section
open MeasureTheory Set Filter Topology Real LPP LPP.Shape LPP.Stationary LPP.Directional LPP.Landscape LPP.LowerTail
namespace KpzJumpAudit

theorem terminalLead_mean {ν : ProbabilityMeasure State}
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : ConditionB μ)
    (p : ℝ) (B : BusemannField) (hν : RecoveringLaw (iidLaw μ) ν)
    (hB : Represents μ p ν B) (hi : ∀ x,Integrable (fromZero x) (ν : Measure State))
    (hme : ∀ x y : Site, (∫ s,increment s x y ∂(ν : Measure State))=
      p*(y-x).1+price μ p*(y-x).2) :
    Integrable (terminalLead B) (iid μ) ∧ (∫ ω,terminalLead B ω ∂iid μ)=price μ p := by
  let y : Site := (0,1)
  let hw := hν.weights_preserving rfl
  have hm : Measurable (fun ω=>B ω 0 y) :=
    (measurable_pi_apply y).comp ((measurable_pi_apply (0:Site)).comp hB.1)
  have H : ∀ᵐ s ∂(ν : Measure State), B (weights s) 0 y=fromZero y s := hB.2.1.mono fun s hs=>hs 0 y
  have H' : fromZero y =ᵐ[(ν : Measure State)] (fun ω=>B ω 0 y) ∘ weights := H.mono fun _ hs=>hs.symm
  have hiB : Integrable (fun ω=>B ω 0 y) (iid μ) :=
    (hw.integrable_comp hm.aestronglyMeasurable).mp ((hi y).congr H')
  have hmean : (∫ ω,B ω 0 y ∂iid μ)=price μ p := by
    rw [←hw.map_eq,integral_map hw.measurable.aemeasurable hm.aestronglyMeasurable,
      integral_congr_ae H]
    change (∫ s,increment s 0 y ∂(ν : Measure State))=_
    rw [hme 0 y]
    simp [y]
  have hw0 := hμ.integrable_weight (0:Site)
  have hw1 := hμ.integrable_weight y
  have hweight (a : Site) : (∫ ω,ω a ∂iid μ)=∫ u,u ∂μ := by
    have H := (measurePreserving_eval_infinitePi (fun _ : Site=>μ) a)
    calc
      _ = (∫ u, u ∂Measure.map (fun ω=>ω a) (iid μ)) :=
        (integral_map H.measurable.aemeasurable aestronglyMeasurable_id).symm
      _ = _ := by
        change (∫ u, u ∂Measure.map (Function.eval a) (Measure.infinitePi fun _ : Site=>μ))=_
        rw [H.map_eq]
  refine ⟨(hiB.add hw1).sub hw0,?_⟩
  unfold terminalLead
  rw [integral_sub (f:=fun ω=>B ω 0 y+ω y) (g:=fun ω=>ω 0) (hiB.add hw1) hw0,
    integral_add hiB hw1,hmean,hweight y,hweight 0]
  ring

/-- Complete untested L1 terminal maximum approximation (15.2) for
the actual Uniform law and all fixed finite source lists. The separate
decorrelation against a converging bounded test is not asserted. -/
theorem uniform_terminal_max_L1 (v : ℝ) (hv : v∈Ioo (0:ℝ) 1) :
    ∃ B : BusemannField, Measurable B ∧ BusemannLimit uniformWeights v B ∧
      Integrable (terminalLead B) (iid uniformWeights) ∧
      (∫ ω,terminalLead B ω ∂iid uniformWeights)=
        price uniformWeights (label uniformWeights (deriv (simplex uniformWeights) v)) ∧
      ∀ {I : Type*} [Fintype I] [Nonempty I] (a : I→Site) (prices : I→ℝ) (z : ℕ→Site),
        InDirection v z →
        Tendsto (fun n=>∫ ω,|finitePricedMax a prices ω (z n)-finitePricedMax a prices ω (z n-(0,1))-
          terminalLead B (halfTurn (z n) ω)| ∂iid uniformWeights) atTop (𝓝 0) := by
  let d := deriv (simplex uniformWeights) v
  let p := label uniformWeights d
  have hp := mean_lt_label uniform_conditionB d
  have hcontact : v∈simplexContacts uniformWeights (LPP.Shape.slope uniformWeights p) := by
    change v∈simplexContacts uniformWeights (LPP.Shape.slope uniformWeights (label uniformWeights d))
    rw [slope_label uniform_conditionB]
    exact deriv_contact uniform_conditionB hv ((simplex_regular uniform_conditionB).1 _ hv)
  obtain ⟨C,hC,H⟩ := directional_field uniform_conditionB hp le_rfl
  obtain ⟨ν,B,hν,hh,hi,he,hs,hcl,hrep,hm⟩ := H p (left_mem_Icc.mpr le_rfl)
  obtain ⟨hiT,hT⟩ := terminalLead_mean uniformWeights uniform_conditionB p B hν hrep hi he
  refine ⟨B,hrep.1,hrep.limit hcontact,hiT,hT,?_⟩
  intro I _ _ a prices z hz
  apply terminal_max_L1 uniformWeights uniform_conditionB B hrep.1 hiT a prices z
  · intro i
    filter_upwards [hz.eventually_le hv (north (a i))] with n H
    apply le_sub_iff_add_le.mpr
    change ((a i).1+0,(a i).2+1)≤z n
    simpa [north] using H
  · intro i
    exact actual_all_pairs_L1 uniformWeights uniform_conditionB hν p B hrep hi v hcontact hp
      (fun n=>z n-a i) (direction_sub_const hv hz (a i)) 0 (0,1)

#print axioms terminalLead_mean
#print axioms uniform_terminal_max_L1
end KpzJumpAudit
