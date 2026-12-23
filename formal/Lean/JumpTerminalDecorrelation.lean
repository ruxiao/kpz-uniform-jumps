import JumpActualTerminalL1
import JumpIntegrableMixing
import JumpMovingTests

noncomputable section
open Classical MeasureTheory Set Filter Topology LPP LPP.Shape LPP.Directional LPP.Landscape LPP.LowerTail
namespace KpzJumpAudit

theorem escapes_of_direction {v : ℝ} {z : ℕ→Site} (hz : InDirection v z) :
    escapesFinite z := by
  intro S
  have H : ∀ᶠ n in atTop, ∀ i∈S,lengthOne i<lengthOne (z n) :=
    (eventually_all_finset S).2 fun i _=>hz.1.eventually (eventually_gt_atTop (lengthOne i))
  exact H.mono fun n hn h=>lt_irrefl _ (hn (z n) h)

theorem finitePricedMax_integrable {I : Type*} [Fintype I] [Nonempty I]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : ConditionB μ)
    (a : I→Site) (p : I→ℝ) (z : Site) :
    Integrable (fun ω=>finitePricedMax a p ω z) (iid μ) := by
  let F (i : I) (ω : FieldΩ) := p i+passageTo ω (a i) z
  have hF (i : I) : Integrable (F i) (iid μ) :=
    (integrable_const _).add (passageTo_integrable μ hμ (a i) z)
  apply (integrable_finsetSum Finset.univ (fun i _=>(hF i).abs)).mono'
    (finitePricedMax_measurable a p z).aestronglyMeasurable
  apply Eventually.of_forall
  intro ω
  let S := ∑ i,|F i ω|
  have hsum (i : I) : |F i ω|≤S :=
    Finset.single_le_sum (f:=fun i=>|F i ω|) (fun i _=>abs_nonneg _) (Finset.mem_univ i)
  rw [Real.norm_eq_abs]
  change |Finset.univ.sup' Finset.univ_nonempty (fun i=>F i ω)|≤S
  apply abs_le.mpr
  refine ⟨?_,Finset.sup'_le _ _ (fun i _=>(le_abs_self _).trans (hsum i))⟩
  let i : I := Classical.choice inferInstance
  have hi := Finset.le_sup' (s:=Finset.univ) (fun j=>F j ω) (Finset.mem_univ i)
  linarith [(abs_le.mp (hsum i)).1]

theorem tendsto_of_abs_bounded_by_null {f h : ℕ→ℝ}
    (h0 : Tendsto h atTop (𝓝 0)) (hb : ∀ n,|f n|≤h n) :
    Tendsto f atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using h0.neg) h0 ?_ ?_
  · exact Eventually.of_forall fun n=>(abs_le.mp (hb n)).1
  · exact Eventually.of_forall fun n=>(abs_le.mp (hb n)).2

theorem terminal_decorrelation_of_L1 (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (z : ℕ→Site) (hz : escapesFinite z)
    (G : FieldΩ→ℝ) (hmG : Measurable G) (hiG : Integrable G (iid μ)) (q : ℝ)
    (hq : (∫ ω,G ω ∂iid μ)=q)
    (D : ℕ→FieldΩ→ℝ) (hiD : ∀ n,Integrable (D n) (iid μ))
    (hD : Tendsto (fun n=>∫ ω,|D n ω-G (halfTurn (z n) ω)| ∂iid μ) atTop (𝓝 0))
    (T : ℕ→FieldΩ→ℝ) (A : FieldΩ→ℝ)
    (hT : ∀ n,Measurable (T n)) (hA : Measurable A)
    {C : ℝ} (hC : 0≤C) (hbT : ∀ n ω,|T n ω|≤C) (hbA : ∀ ω,|A ω|≤C)
    (hprob : TendstoInMeasure (iid μ) T atTop A) :
    Tendsto (fun n=>∫ ω,T n ω*(D n ω-q) ∂iid μ) atTop (𝓝 0) := by
  let P := iid μ
  let g (ω : FieldΩ) := G ω-q
  have hmg : Measurable g := hmG.sub measurable_const
  have hig : Integrable g P := hiG.sub (integrable_const _)
  have hgm : (∫ ω,g ω ∂P)=0 := by
    unfold g
    rw [integral_sub hiG (integrable_const _),integral_const,hq]
    simp [P]
  have hg1 := moving_halfTurn_integrable_mixing μ z hz A g hA hmg hig hC hbA
  unfold ExpMix at hg1
  rw [hgm,mul_zero] at hg1
  have erw := moving_test_abs_L1 μ z g hig T A hT hA hC hbT hbA hprob
  have hg2 : Tendsto (fun n=>∫ ω,(T n ω-A ω)*g (halfTurn (z n) ω) ∂P) atTop (𝓝 0) :=
    tendsto_of_abs_bounded_by_null erw (fun _=>abs_integral_le_integral_abs)
  have hg3 : Tendsto (fun n=>∫ ω,T n ω*(D n ω-G (halfTurn (z n) ω)) ∂P) atTop (𝓝 0) :=
    tendsto_of_abs_bounded_by_null (by simpa using hD.const_mul C)
      (fun n=>abs_integral_weighted_le (hT n) ((hiD n).sub (integ_halfTurn_comp μ _ hiG)) hC (hbT n))
  have H := (hg1.add hg2).add hg3
  simp only [add_zero] at H
  apply H.congr
  intro n
  have H1 := bounded_mul_integrable hA (integ_halfTurn_comp μ (z n) hig) hC hbA
  have H2 := bounded_mul_integrable ((hT n).sub hA) (integ_halfTurn_comp μ (z n) hig)
    (by positivity : 0≤2*C) (fun w=>by
      change |T n w-A w|≤2*C
      linarith [(abs_sub _ _).trans (add_le_add (hbT n w) (hbA w))])
  have H3 := bounded_mul_integrable (hT n) ((hiD n).sub (integ_halfTurn_comp μ (z n) hiG)) hC (hbT n)
  change Integrable (fun ω=>A ω*g (halfTurn (z n) ω)) P at H1
  change Integrable (fun ω=>(T n ω-A ω)*g (halfTurn (z n) ω)) P at H2
  change Integrable (fun ω=>T n ω*(D n ω-G (halfTurn (z n) ω))) P at H3
  change ((∫ ω,A ω*g (halfTurn (z n) ω) ∂P)+
    (∫ ω,(T n ω-A ω)*g (halfTurn (z n) ω) ∂P))+
    (∫ ω,T n ω*(D n ω-G (halfTurn (z n) ω)) ∂P) = _
  let F1 : FieldΩ→ℝ := fun ω=>A ω*g (halfTurn (z n) ω)
  let F2 : FieldΩ→ℝ := fun ω=>(T n ω-A ω)*g (halfTurn (z n) ω)
  let F3 : FieldΩ→ℝ := fun ω=>T n ω*(D n ω-G (halfTurn (z n) ω))
  change Integrable F1 P at H1
  change Integrable F2 P at H2
  change Integrable F3 P at H3
  change (∫ ω,F1 ω ∂P)+(∫ ω,F2 ω ∂P)+(∫ ω,F3 ω ∂P)=_
  calc
    _ = ∫ ω,((F1+F2)+F3) ω ∂P := by
      exact (congrArg (fun v=>v+(∫ ω,F3 ω ∂P)) (integral_add H1 H2).symm).trans (integral_add (H1.add H2) H3).symm
    _ = _ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun w=>by change F1 w+F2 w+F3 w=_; dsimp [F1,F2,F3,g]; ring

/-- True finite-source terminal update against bounded tests converging
in probability, for the fixed iid Uniform law. -/
theorem uniform_terminal_decorr {I : Type*} [Fintype I] [Nonempty I]
    (v : ℝ) (hv : v∈Ioo (0:ℝ) 1) (a : I→Site) (p : I→ℝ) (z : ℕ→Site)
    (hz : InDirection v z)
    (T : ℕ→FieldΩ→ℝ) (A : FieldΩ→ℝ)
    (hT : ∀ n,Measurable (T n)) (hA : Measurable A)
    {C : ℝ} (hC : 0≤C) (hbT : ∀ n ω,|T n ω|≤C) (hbA : ∀ ω,|A ω|≤C)
    (hprob : TendstoInMeasure (iid uniformWeights) T atTop A) :
    Tendsto (fun n=>∫ ω,T n ω*(finitePricedMax a p ω (z n)-
      finitePricedMax a p ω (z n-(0,1))-
      price uniformWeights (label uniformWeights (deriv (simplex uniformWeights) v))) ∂iid uniformWeights)
      atTop (𝓝 0) := by
  obtain ⟨B,hmB,_,hiG,hq,hL1⟩ := uniform_terminal_max_L1 v hv
  have hmG : Measurable (terminalLead B) := by
    unfold terminalLead
    exact (((measurable_pi_apply (0,1)).comp ((measurable_pi_apply (0:Site)).comp hmB)).add
      (measurable_pi_apply (0,1))).sub (measurable_pi_apply 0)
  exact terminal_decorrelation_of_L1 uniformWeights z (escapes_of_direction hz)
    (terminalLead B) hmG hiG _ hq (fun n ω=>finitePricedMax a p ω (z n)-finitePricedMax a p ω (z n-(0,1)))
    (fun n=>(finitePricedMax_integrable uniformWeights uniform_conditionB a p _).sub
      (finitePricedMax_integrable uniformWeights uniform_conditionB a p _))
    (hL1 a p z hz) T A hT hA hC hbT hbA hprob

#print axioms terminal_decorrelation_of_L1
#print axioms uniform_terminal_decorr
end KpzJumpAudit
