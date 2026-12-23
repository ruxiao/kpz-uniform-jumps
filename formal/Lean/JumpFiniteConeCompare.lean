import JumpFiniteActualGain
import JumpReachablePassage
import JumpCompetitionTestLimit

noncomputable section
open Classical MeasureTheory Set Filter ProbabilityTheory LPP LPP.Directional LPP.Landscape LPP.LowerTail
namespace KpzJumpAudit

theorem passageTo_congr_rectangle (ω η : Site→ℝ) (a b : Site)
    (h : ∀ v,a≤v→v≤b→layer v<layer b→ω v=η v) :
    passageTo ω a b=passageTo η a b := by
  by_cases hab : a≤b
  · have H := pricedPathScore_congr_rectangle ω η 0 a b h
    simpa [pricedPathScore,passageTo,hab,WithBot.coe_inj] using H
  · simp [passageTo,hab]

theorem finiteCompetition_passage_cone (p : ℝ) (r u : ℤ) (hr : 0≤r) (hu : 0≤u) (T : ℕ)
    (ω : Site→ℝ) (a z : Site) (ha : (0:Site)≤a ∨ rightSource r u≤a) (hTz : layer z+u≤T) :
    passageTo (finiteCompetitionField p r u hr hu T ω) a z=
      passageTo (liftReach r u (reachOutput p r u hr hu ω)) a z := by
  apply passageTo_congr_rectangle
  intro v hv _ ht
  have hR := ha.imp (fun h=>h.trans hv) (fun h=>h.trans hv)
  have H := finiteCompetitionField_coherent p r u hr hu T ((layer v+u).toNat+1)
    ω v hR (by omega) (by omega)
  simpa [liftReach,hR,reachOutput] using H

theorem finiteCompetition_margin_cone (p : ℝ) (r u : ℤ) (hr : 0≤r) (hu : 0≤u) (T : ℕ)
    (ω : Site→ℝ) (z : Site) (hTz : layer z+u≤T) :
    margin (finiteCompetitionField p r u hr hu T ω) p (rightSource r u) z=
      coneMargin p r u (fun _=>z) 0 (reachOutput p r u hr hu ω) := by
  unfold margin coneMargin
  rw [finiteCompetition_passage_cone p r u hr hu T ω (rightSource r u) z (Or.inr le_rfl) hTz,
      finiteCompetition_passage_cone p r u hr hu T ω 0 z (Or.inl le_rfl) hTz]
  ring

theorem margin_measurable (p : ℝ) (C z : Site) : Measurable (fun ω=>margin ω p C z) :=
  (measurable_const.add (passageTo_measurable C z)).sub (passageTo_measurable 0 z)

theorem twoPriced_measurable (p : ℝ) (C z : Site) : Measurable (fun ω=>twoPriced ω p C z) :=
  (passageTo_measurable 0 z).max (measurable_const.add (passageTo_measurable C z))

theorem finiteCompetition_margin_map (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (p : ℝ) (r u : ℤ) (hr : 0≤r) (hu : 0≤u) (T : ℕ) (z : Site) (hTz : layer z+u≤T) :
    (iid μ).map (fun ω=>margin (finiteCompetitionField p r u hr hu T ω) p (rightSource r u) z)=
      (iid μ).map (fun ω=>margin ω p (rightSource r u) z) := by
  let H := coneMargin p r u (fun _=>z) 0
  have hH : Measurable H := coneMargin_measurable p r u _ _
  have h1 : (fun ω=>margin (finiteCompetitionField p r u hr hu T ω) p (rightSource r u) z)=
      H ∘ reachOutput p r u hr hu := funext fun ω=>finiteCompetition_margin_cone p r u hr hu T ω z hTz
  have h2 : (fun ω=>margin ω p (rightSource r u) z)=H ∘ restrictReach r u := by
    funext ω
    change p+passageTo ω (rightSource r u) z-passageTo ω 0 z =
      p+(passageTo (liftReach r u (restrictReach r u ω)) (rightSource r u) z-
        passageTo (liftReach r u (restrictReach r u ω)) 0 z)
    rw [restrictReach_passage r u ω (rightSource r u) z (Or.inr le_rfl),
      restrictReach_passage r u ω 0 z (Or.inl le_rfl)]
    ring
  rw [h1,h2,←Measure.map_map hH (reachOutput_measurable p r u hr hu),
    ←Measure.map_map hH (restrictReach_preserving μ r u).measurable,
    (reachable_iid_law μ p r u hr hu).map_eq,(restrictReach_preserving μ r u).map_eq]

def historyFill {N M : ℕ} (z : {i : Fin N // i.val<M}→ℝ) (i : Fin N) : ℝ :=
  if h : i.val<M then z ⟨i,h⟩ else 0

theorem historyFill_measurable {N M : ℕ} :
    Measurable (historyFill (N:=N) (M:=M)) := by
  apply Measurable.of_eval
  intro i
  unfold historyFill
  split
  · exact measurable_pi_apply _
  · exact measurable_const

theorem finiteCompetition_stat_indep {A : Type*} [MeasurableSpace A]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (p : ℝ) (r u : ℤ)
    (hr : 0≤r) (hu : 0≤u) (T : ℕ) (U : (Site→ℝ)→ℝ)
    (hU : IndepFun (fun ω (i : {i : Fin ((T+1)*T) // i.val<T*T})=>
      actualOutput (squareReadGrid T) p r u hr hu ω i.val) U (iid μ))
    (f : (Site→ℝ)→A) (hf : Measurable f) :
    IndepFun (fun ω=>f (finiteCompetitionField p r u hr hu T ω)) U (iid μ) := by
  let G := squareReadGrid T
  let H (x : {i : Fin ((T+1)*T) // i.val<T*T}→ℝ) := f (paddedEnvironment G u (historyFill x))
  have hA : Measurable (paddedEnvironment G u) :=
    Measurable.of_eval fun x=>readWeights_measurable G _ _
  have hm : Measurable H := hf.comp (hA.comp historyFill_measurable)
  have h := hU.comp hm measurable_id
  have he (ω : Site→ℝ) :
      H (fun i=>actualOutput G p r u hr hu ω i.val)=f (finiteCompetitionField p r u hr hu T ω) := by
    change f (paddedEnvironment G u (historyFill fun i=>actualOutput G p r u hr hu ω i.val)) =
      f (paddedEnvironment G u (actualOutput G p r u hr hu ω))
    apply congrArg f
    apply padded_eq_prefix
    intro i hi
    simp [historyFill,hi]
  exact h.congr (Eventually.of_forall he) (Eventually.of_forall fun _=>rfl)

#print axioms finiteCompetition_margin_map
#print axioms finiteCompetition_stat_indep
end KpzJumpAudit
