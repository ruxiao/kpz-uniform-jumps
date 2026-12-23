import JumpStationaryWidthAlgebra
import JumpStationaryPositivePart
import JumpStationaryPassage

noncomputable section
open Classical MeasureTheory Set LPP.Shape LPP.Stationary LPP.Directional LPP.Landscape
namespace KpzJumpAudit.FiniteLPP

theorem score_integral_of_segment {ν : ProbabilityMeasure State} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : LPP.ConditionB μ) (hν : RecoveringLaw (iidLaw μ) ν) {N : ℕ} (a : Segment N) (b d : ℝ) :
    Integrable (fun s => Seg.score a (fromStationary N s) b d) (ν:Measure State) ∧
    (∫ s,max 0 (-Seg.score a (fromStationary N s) b d) ∂(ν:Measure State))=
      endpointNegMean (Seg.len a) ⟨Seg.disp a,by have := Seg.dispBound a;omega⟩ (μ:Measure ℝᵒᵈ) b d := by
  letI hd : IsProbabilityMeasure (μ:Measure ℝᵒᵈ) := inferInstanceAs (IsProbabilityMeasure μ)
  let y : Fin (Seg.len a+1) := ⟨Seg.disp a,by have := Seg.dispBound a;omega⟩
  let P : Measure (Site (Seg.len a) → ℝᵒᵈ) := Measure.infinitePi (fun _ : Site (Seg.len a) => (μ:Measure ℝᵒᵈ))
  let f := fun s=>Seg.env a (fromStationary N s)
  let S := fun ω=>endpointScore y ω b d
  have hμ' : ∀ᵐ w ∂(μ : Measure ℝᵒᵈ),0≤OrderDual.ofDual w ∧ OrderDual.ofDual w≤1 := by
    change ∀ᵐ w ∂μ,w∈Icc (0:ℝ) 1
    rw [←hμ.support];exact Measure.support_mem_ae
  have hf : MeasurePreserving f (ν:Measure State) P := (@Seg.env_law N a (μ:Measure ℝᵒᵈ) hd).comp (stationary_site_law N μ hν)
  have hi : Integrable S P := @endpoint_integrable _ y (μ:Measure ℝᵒᵈ) hd hμ' b d
  have hm : Measurable S := endpoint_score_measurable y b d
  constructor
  · change Integrable (fun s=>S (f s)) (ν:Measure State)
    exact ((integrable_map_measure hm.aestronglyMeasurable hf.measurable.aemeasurable).mp (by rw [hf.map_eq];exact hi))
  · change (∫ s,(fun w=>max 0 (-S w)) (f s) ∂(ν:Measure State))=∫ w,max 0 (-S w) ∂P
    have hg : Measurable (fun w=>max 0 (-S w)) := measurable_const.max hm.neg
    have H := integral_map (μ:=(ν:Measure State)) hf.measurable.aemeasurable hg.aestronglyMeasurable
    rw [hf.map_eq] at H
    exact H.symm

/-- Test the two extreme endpoints with stationary input pinned at the
rightmost endpoint. Only two passage/cocycle comparisons are used. -/
theorem stationary_two_ends {ν : ProbabilityMeasure State} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : LPP.ConditionB μ) (hν : RecoveringLaw (iidLaw μ) ν)
    (p q : ℝ) (hi : ∀ x,Integrable (fromZero x) (ν:Measure State))
    (he : ∀ x y : LPP.Site,(∫ s,increment s x y ∂(ν:Measure State))=p*(y-x).1+q*(y-x).2)
    (T : ℕ) (l r : Fin (T+1)) (hlr : l.val≤r.val) :
    let x := reflectedAt T T
    let yl := reflectedAt 0 (T-l.val)
    let yr := reflectedAt 0 (T-r.val)
    (∫ s,max 0 (centered p q yl yr s) ∂(ν:Measure State))≤
      endpointNegMean T l (μ:Measure ℝᵒᵈ) q (p-q)+endpointNegMean T r (μ:Measure ℝᵒᵈ) q (p-q) := by
  dsimp only
  let N := 2*T
  let ht : 0+T≤N := by unfold N;omega
  let hp : T+T≤N := by unfold N;omega
  let al := terminalSeg N 0 T T ht le_rfl hp l
  let ar := terminalSeg N 0 T T ht le_rfl hp r
  let x := reflectedAt T T
  let yl := reflectedAt 0 (T-l.val)
  let yr := reflectedAt 0 (T-r.val)
  let A := fun s=>Seg.score ar (fromStationary N s) q (p-q)
  let B := fun s=>Seg.score al (fromStationary N s) q (p-q)
  let X := centered p q yl yr
  let M := centered p q x yr
  have hcmp (s : State) (hs : ∀ v,Update v s) (y : Fin (T+1)) :
      Seg.score (terminalSeg N 0 T T ht le_rfl hp y) (fromStationary N s) q (p-q) ≤
        centered p q x (reflectedAt 0 (T-y.val)) s := by
    rw [terminal_score_eq_passage ht le_rfl hp p q s y]
    have h := passage_le_increment hs (reflectedAt_reachable 0 T T y.val (by omega) (by omega))
    have hplane : p*((reflectedAt 0 (T-y.val))-x).1+q*((reflectedAt 0 (T-y.val))-x).2 =
        q*(T:ℝ)+(p-q)*y.val := by
      unfold x reflectedAt
      simp only [Prod.fst_sub,Prod.snd_sub,Int.cast_sub,Int.cast_neg,Int.cast_natCast]
      rw [Nat.cast_sub (by omega : y.val≤T)]
      ring
    unfold centered
    rw [hplane]
    change LPP.passage (weights s) (reflectedAt_reachable 0 T T y.val (by omega) (by omega))-q*(T:ℝ)-(p-q)*y.val ≤ increment s x (reflectedAt 0 (T-y.val))-(q*(T:ℝ)+(p-q)*y.val)
    have h' : LPP.passage (weights s) (reflectedAt_reachable 0 T T y.val (by omega) (by omega)) ≤ increment s x (reflectedAt 0 (T-y.val)) := by simpa only [zero_add,x] using h
    linarith only [h']
  have hM : ∀ᵐ s ∂(ν:Measure State),max (A s) (X s+B s)≤M s := by
    filter_upwards [hν.localRule] with s hs
    have hr := hcmp s hs r
    have hl := hcmp s hs l
    change A s≤M s at hr
    change B s≤centered p q x yl s at hl
    have h := centered_add p q s x yl yr
    exact max_le hr (by dsimp [X,M]; linarith only [hl,h])
  obtain ⟨hAi,hAn⟩ := score_integral_of_segment μ hμ hν ar q (p-q)
  obtain ⟨hBi,hBn⟩ := score_integral_of_segment μ hμ hν al q (p-q)
  have HA : (∫ s,max 0 (-A s) ∂(ν:Measure State))=endpointNegMean T r (μ:Measure ℝᵒᵈ) q (p-q) := hAn
  have HB : (∫ s,max 0 (-B s) ∂(ν:Measure State))=endpointNegMean T l (μ:Measure ℝᵒᵈ) q (p-q) := hBn
  have H := KpzJumpAudit.stationary_two_attachments (integrable_centered hi p q yl yr) hAi hBi
    (integrable_centered hi p q x yr) hM (integral_centered hi he x yr)
  change (∫ s,max 0 (X s) ∂(ν:Measure State))≤(∫ s,max 0 (-A s) ∂(ν:Measure State))+(∫ s,max 0 (-B s) ∂(ν:Measure State)) at H
  rw [HA,HB,add_comm] at H
  exact H


#print axioms stationary_two_ends
end KpzJumpAudit.FiniteLPP
