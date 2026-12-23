import JumpInsertionJointLaw

noncomputable section
open Classical MeasureTheory Set ProbabilityTheory Filter LPP LPP.Shape LPP.Directional LPP.Landscape LPP.LowerTail
namespace KpzJumpAudit

theorem cone_observable_expectation (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (p : ℝ) (r u : ℤ) (hr : 0≤r) (hu : 0≤u)
    (f : (Reach r u→ℝ)→ℝ) (hf : Measurable f) :
    (∫ ω,f (reachOutput p r u hr hu ω) ∂iid μ)=
      (∫ ω,f (restrictReach r u ω) ∂iid μ) := by
  let A := reachable_iid_law μ p r u hr hu
  let B := restrictReach_preserving μ r u
  have h0 : (iid μ).map (reachOutput p r u hr hu)=(iid μ).map (restrictReach r u) :=
    A.map_eq.trans B.map_eq.symm
  exact (integral_map A.measurable.aemeasurable (hf.aestronglyMeasurable)).symm.trans
    ((congrArg (fun P=>∫ w,f w ∂P) h0).trans
      (integral_map B.measurable.aemeasurable hf.aestronglyMeasurable))

theorem cone_observable_integrable (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (p : ℝ) (r u : ℤ) (hr : 0≤r) (hu : 0≤u)
    (f : (Reach r u→ℝ)→ℝ) (hf : Measurable f)
    (hi : Integrable (fun ω=>f (restrictReach r u ω)) (iid μ)) :
    Integrable (fun ω=>f (reachOutput p r u hr hu ω)) (iid μ) := by
  have H := (restrictReach_preserving μ r u).integrable_comp hf.aestronglyMeasurable |>.mp hi
  exact ((reachable_iid_law μ p r u hr hu).integrable_comp hf.aestronglyMeasurable).mpr H

theorem finiteCompetition_twoPriced_pullback (p : ℝ) (r u : ℤ) (hr : 0≤r) (hu : 0≤u)
    (T : ℕ) (z : Site) (hTz : layer z+u≤T) :
    (fun ω=>twoPriced (finiteCompetitionField p r u hr hu T ω) p (rightSource r u) z)=
      (fun ω=>twoPriced (liftReach r u (reachOutput p r u hr hu ω)) p (rightSource r u) z) := by
  funext ω
  unfold twoPriced
  rw [finiteCompetition_passage_cone p r u hr hu T ω 0 z (Or.inl le_rfl) hTz,
    finiteCompetition_passage_cone p r u hr hu T ω (rightSource r u) z (Or.inr le_rfl) hTz]

theorem restrict_twoPriced (r u : ℤ) (p : ℝ) (z : Site) (ω : Site→ℝ) :
    twoPriced (liftReach r u (restrictReach r u ω)) p (rightSource r u) z=
      twoPriced ω p (rightSource r u) z := by
  unfold twoPriced
  rw [restrictReach_passage r u ω 0 z (Or.inl le_rfl),
      restrictReach_passage r u ω (rightSource r u) z (Or.inr le_rfl)]

theorem finiteCompetition_twoPriced_integrable_mean (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : ConditionB μ) (p : ℝ) (r u : ℤ) (hr : 0≤r) (hu : 0≤u)
    (T : ℕ) (z : Site) (hTz : layer z+u≤T) :
    let G (ω : Site→ℝ) := twoPriced (finiteCompetitionField p r u hr hu T ω) p (rightSource r u) z
    Integrable G (iid μ) ∧ (∫ ω,G ω ∂iid μ)=(∫ ω,twoPriced ω p (rightSource r u) z ∂iid μ) := by
  let f (ν : Reach r u→ℝ) := twoPriced (liftReach r u ν) p (rightSource r u) z
  have hf : Measurable f := (twoPriced_measurable p (rightSource r u) z).comp (liftReach_measurable r u)
  have he : (fun ω=>f (restrictReach r u ω))=(fun ω=>twoPriced ω p (rightSource r u) z) :=
    funext (restrict_twoPriced r u p z)
  have hp := finiteCompetition_twoPriced_pullback p r u hr hu T z hTz
  dsimp only
  refine ⟨?_,?_⟩
  · rw [hp]
    apply cone_observable_integrable μ p r u hr hu f hf
    rw [he]
    exact twoPriced_integrable μ hμ _ _ _
  · have H := cone_observable_expectation μ p r u hr hu f hf
    rw [he] at H
    rw [hp]
    exact H

theorem measurable_finiteCompetitionField (p : ℝ) (r u : ℤ) (hr : 0≤r) (hu : 0≤u) (T : ℕ) :
    Measurable (finiteCompetitionField p r u hr hu T) := by
  let G := squareReadGrid T
  exact (Measurable.of_eval fun v=>readWeights_measurable G _ _).comp
    (actualOutput_preserving (Measure.dirac (0:ℝ)) G p r u hr hu).measurable

/-- Finite averaged switch bound. The product-law gain on the right
uses an uncoupled original margin and an independent new weight. -/
theorem finite_expected_insertion (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : ConditionB μ)
    (p q : ℝ) (r u : ℤ) (hr : 0<r) (hu : 0<u) (z : Site)
    (hAz : (0:Site)≤z) (hCz : rightSource r u≤z) :
    let C := rightSource r u
    let T := (layer z+u).toNat
    let W := finiteCompetitionField p r u hr.le hu.le T
    let Y (ω : Site→ℝ) := margin (W ω) p C z
    let M (ω : Site→ℝ) := twoPriced ω (p-q) (C+down) z
    let V (ω : Site→ℝ) := twoPriced ω (p-q) (C+down) (z+down)
    (∫ ω : (Site→ℝ)×ℝ, leftInsertionGain q (margin ω.1 p C z) ω.2 ∂(iid μ).prod μ)+
      (∫ ω,positiveTest (Y ω)*(M ω-V ω-q) ∂iid μ)≤
        (∫ ω,max 0 (margin ω (p-q) (C+down) z) ∂iid μ)-
          (∫ ω,max 0 (margin ω p C z) ∂iid μ) := by
  let C := rightSource r u
  let T := (layer z+u).toNat
  let W := finiteCompetitionField p r u hr.le hu.le T
  let Y (ω : Site→ℝ) := margin (W ω) p C z
  let M (ω : Site→ℝ) := twoPriced ω (p-q) (C+down) z
  let V (ω : Site→ℝ) := twoPriced ω (p-q) (C+down) (z+down)
  let G (ω : Site→ℝ) := twoPriced (W ω) p C z
  have hT : (T:ℤ)=layer z+u :=
    Int.toNat_of_nonneg (reachable_time_nonneg r u hr.le hu.le (Or.inl hAz))
  have hTpos : 0<T := by
    have h := layer_mono hAz
    change 0≤layer z at h
    omega
  obtain ⟨U,hU,hInd,hSwitch⟩ := actual_fresh_switch μ p r u hr hu z hAz hCz T hTpos hT
  have hY : Measurable Y := (margin_measurable p C z).comp
    (measurable_finiteCompetitionField p r u hr.le hu.le T)
  have hI : IndepFun Y U (iid μ) := finiteCompetition_stat_indep μ p r u hr.le hu.le T U
    hInd _ (margin_measurable p C z)
  have hmap : (iid μ).map Y=(iid μ).map (fun ω=>margin ω p C z) :=
    finiteCompetition_margin_map μ p r u hr.le hu.le T z hT.ge
  let L (ω : Site→ℝ) := leftInsertionGain q (Y ω) (U ω)
  let R (ω : Site→ℝ) := positiveTest (Y ω)*(M ω-V ω-q)
  have him : Integrable M (iid μ) := twoPriced_integrable μ hμ _ _ _
  have hiv : Integrable V (iid μ) := twoPriced_integrable μ hμ _ _ _
  obtain ⟨hig,hmean⟩ := finiteCompetition_twoPriced_integrable_mean μ hμ p r u hr.le hu.le T z hT.ge
  have hIL : Integrable L (iid μ) := by
    apply Integrable.of_mem_Icc 0 (max 0 (1-q))
      ((leftInsertionGain_measurable q).comp (hY.prodMk hU.measurable)).aemeasurable
    have H := readableWeight_ae_upper μ hμ
    have H' : ∀ᵐ ω ∂iid μ,U ω≤1 :=
      (ae_map_iff hU.measurable.aemeasurable (measurableSet_le measurable_id measurable_const)).mp
        (hU.map_eq.symm ▸ H)
    exact H'.mono fun ω h=>leftInsertionGain_bound q _ _ h
  have hIR : Integrable R (iid μ) :=
    bounded_mul_integrable (positiveTest_measurable.comp hY)
      ((him.sub hiv).sub (integrable_const q)) zero_le_one (fun _=>positiveTest_abs_le _)
  have hpoint (ω : Site→ℝ) : L ω+R ω≤M ω-G ω := by
    have hR := finiteReadRule_actual ω p r u hr.le hu.le z T hT
    by_cases hn : Y ω≤0
    · have hl := (actualLeft_iff_margin (W ω) p r u hr hu z hAz hCz).2 hn
      obtain ⟨π,n,hπ,hgap⟩ := hSwitch ω hl
      have H := actual_finite_left_gain ω (W ω) p q r u hr hu z hAz hCz hR hn π n hπ
      simpa [L,R,leftInsertionGain,positiveTest,hn,not_lt_of_ge hn,hgap] using H
    · have hp : 0<Y ω := lt_of_not_ge hn
      have H := actual_finite_right_gain ω (W ω) p q r u hr hu z hAz hCz hR hp
      simpa [L,R,leftInsertionGain,positiveTest,hn,hp] using H
  have H := integral_mono (hIL.add hIR) (him.sub hig) hpoint
  have hInt : (∫ ω,L ω ∂iid μ) =
      (∫ w : (Site→ℝ)×ℝ,leftInsertionGain q (margin w.1 p C z) w.2 ∂(iid μ).prod μ) :=
    independent_gain_integral_eq (iid μ) (iid μ) μ Y U (fun ω=>margin ω p C z)
      hY hU (margin_measurable p C z) hI hmap _ (leftInsertionGain_measurable q)
  change (∫ ω,L ω+R ω ∂iid μ)≤(∫ ω,M ω-G ω ∂iid μ) at H
  rw [integral_add hIL hIR,integral_sub him hig,hInt] at H
  change (∫ ω,G ω ∂iid μ)=_ at hmean
  rw [hmean] at H
  unfold M at H
  simp_rw [twoPriced_margin_identity] at H
  have hiP := passageTo_integrable μ hμ 0 z
  have hilim (s : ℝ) (a : Site) : Integrable (fun ω=>max 0 (margin ω s a z)) (iid μ) :=
    by
      have hi : Integrable (fun ω=>margin ω s a z) (iid μ) :=
        ((integrable_const s).add (passageTo_integrable μ hμ a z)).sub hiP
      convert hi.pos_part using 1
      funext ω
      exact max_comm _ _
  rw [integral_add hiP (hilim (p-q) (C+down)),integral_add hiP (hilim p C)] at H
  change _ + (∫ ω,R ω ∂iid μ)≤_
  linarith

#print axioms finite_expected_insertion
end KpzJumpAudit
