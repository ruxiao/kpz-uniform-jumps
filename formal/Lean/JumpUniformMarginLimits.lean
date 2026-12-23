import JumpInsertionAnalyticLimit

noncomputable section
open Classical MeasureTheory Set Filter Topology LPP LPP.Shape LPP.Stationary LPP.Directional LPP.Landscape LPP.LowerTail
namespace KpzJumpAudit

theorem uniform_direction_integrable_B (v : ℝ) (hv : v∈Ioo (0:ℝ) 1) :
    ∃ B : BusemannField, Measurable B ∧ BusemannLimit uniformWeights v B ∧
      (∀ a b,Integrable (fun ω=>B ω a b) (iid uniformWeights)) ∧
      ∀ (a b : Site) (z : ℕ→Site),InDirection v z →
        Tendsto (fun n=>∫ ω,|passageError B a b (z n) ω| ∂iid uniformWeights) atTop (𝓝 0) := by
  obtain ⟨B,hm,hB,hL⟩ := uniform_all_pairs_L1 v hv
  let d := deriv (simplex uniformWeights) v
  let p := label uniformWeights d
  have hp := mean_lt_label uniform_conditionB d
  have hc : v∈simplexContacts uniformWeights (LPP.Shape.slope uniformWeights p) := by
    change v∈simplexContacts uniformWeights (LPP.Shape.slope uniformWeights (label uniformWeights d))
    rw [slope_label uniform_conditionB]
    exact deriv_contact uniform_conditionB hv ((simplex_regular uniform_conditionB).1 _ hv)
  obtain ⟨C,hC,H⟩ := directional_field uniform_conditionB hp le_rfl
  obtain ⟨ν,B',hν,hh,hi,he,hs,hcl,hrep,hB'⟩ := H p (left_mem_Icc.mpr le_rfl)
  have hbe := hB.unique (hrep.limit hc) hv
  refine ⟨B,hm,hB,?_,hL⟩
  intro a b
  have hBm : Measurable (fun ω=>B' ω a b) :=
    (measurable_pi_apply b).comp ((measurable_pi_apply a).comp hrep.1)
  have H0 : Integrable (fun s=>increment s a b) (ν : Measure State) := integrable_increment hi a b
  have hIB' : Integrable (fun ω=>B' ω a b) (iid uniformWeights) := by
    apply ((hν.weights_preserving rfl).integrable_comp hBm.aestronglyMeasurable).mp
    apply H0.congr
    filter_upwards [hrep.2.1] with s H
    exact (H a b).symm
  exact hIB'.congr (hbe.mono fun ω H=>congrArg (fun f=>f a b) H.symm)

theorem margin_limit_L1 (v : ℝ) (B : BusemannField) (z : ℕ→Site) (hz : InDirection v z)
    (hB : ∀ (a b : Site) (z : ℕ→Site),InDirection v z →
       Tendsto (fun n=>∫ ω,|passageError B a b (z n) ω| ∂iid uniformWeights) atTop (𝓝 0))
    (p : ℝ) (C : Site) :
    Tendsto (fun n=>∫ ω,|margin ω p C (z n)-(p-B ω 0 C)| ∂iid uniformWeights) atTop (𝓝 0) := by
  apply (hB 0 C z hz).congr
  intro n
  apply integral_congr_ae
  exact Eventually.of_forall fun ω=>by
    change |passageError B 0 C (z n) ω|=|margin ω p C (z n)-(p-B ω 0 C)|
    rw [show margin ω p C (z n)-(p-B ω 0 C)= -passageError B 0 C (z n) ω by unfold margin passageError; ring,
      abs_neg]

theorem margin_tendsto_ae (v : ℝ) (B : BusemannField) (z : ℕ→Site) (hz : InDirection v z)
    (hB : BusemannLimit uniformWeights v B) (p : ℝ) (C : Site) :
    ∀ᵐ ω ∂iid uniformWeights,Tendsto (fun n=>margin ω p C (z n)) atTop (𝓝 (p-B ω 0 C)) := by
  filter_upwards [hB] with ω H
  apply ((tendsto_const_nhds (x:=p)).sub (H 0 C z hz)).congr
  intro n
  unfold margin
  ring

theorem uniform_stopLoss_margin (v : ℝ) (B : BusemannField) (z : ℕ→Site) (hz : InDirection v z)
    (hi : ∀ a b,Integrable (fun ω=>B ω a b) (iid uniformWeights))
    (hB : ∀ (a b : Site) (z : ℕ→Site),InDirection v z →
       Tendsto (fun n=>∫ ω,|passageError B a b (z n) ω| ∂iid uniformWeights) atTop (𝓝 0))
    (p : ℝ) (C : Site) :
    Tendsto (fun n=>∫ ω,max 0 (margin ω p C (z n)) ∂iid uniformWeights) atTop
      (𝓝 (∫ ω,max 0 (p-B ω 0 C) ∂iid uniformWeights)) := by
  apply stopLoss_L1_tendsto _ _ _ _ (margin_limit_L1 v B z hz hB p C)
  · intro n
    exact ((integrable_const p).add (passageTo_integrable uniformWeights uniform_conditionB C _)).sub
      (passageTo_integrable uniformWeights uniform_conditionB 0 _)
  · exact (integrable_const p).sub (hi 0 C)

#print axioms uniform_direction_integrable_B
#print axioms uniform_stopLoss_margin
end KpzJumpAudit
