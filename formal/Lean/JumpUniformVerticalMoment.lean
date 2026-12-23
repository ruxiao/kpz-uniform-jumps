import JumpUniformDirectionalL2
import JumpUniformStopLossInsertion
import JumpInsertionVariance

noncomputable section
open Classical MeasureTheory Set Filter Topology ProbabilityTheory LPP LPP.Shape LPP.Stationary LPP.Directional LPP.Landscape LPP.LowerTail
open scoped ENNReal
namespace KpzJumpAudit

theorem vertical_square_from_stoploss
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : ConditionB μ)
    (F G : (Site→ℝ)→ℝ) (hF : Measurable F) (hG : Measurable G)
    (hF2 : MemLp F 2 (iid μ)) (hG2 : MemLp G 2 (iid μ))
    (q m : ℝ) (hmean : (∫ ω,F ω ∂iid μ)=m)
    (hmean' : (∫ ω,G ω ∂iid μ)=m+q)
    (h : ∀ᵐ p : ℝ ∂volume,
      (∫ w : (Site→ℝ)×ℝ,leftInsertionGain q (p+F w.1) w.2 ∂(iid μ).prod μ) ≤
        (∫ ω,max 0 (p-q+G ω) ∂iid μ)-(∫ ω,max 0 (p+F ω) ∂iid μ)) :
    (∫ u,(max 0 (u-q))^2 ∂μ) ≤
      (∫ ω,(G ω-(m+q))^2 ∂iid μ)-(∫ ω,(F ω-m)^2 ∂iid μ) := by
  let P := (iid μ).prod μ
  let X (w : (Site→ℝ)×ℝ) := F w.1-m
  let Y (w : (Site→ℝ)×ℝ) := G w.1-(m+q)
  let U (w : (Site→ℝ)×ℝ) := w.2-q
  have hfm : MemLp (fun ω=>F ω-m) 2 (iid μ) := hF2.sub (memLp_const m)
  have hgm : MemLp (fun ω=>G ω-(m+q)) 2 (iid μ) := hG2.sub (memLp_const _)
  have hx2 : MemLp X 2 P := hfm.comp_measurePreserving measurePreserving_fst
  have hy2 : MemLp Y 2 P := hgm.comp_measurePreserving measurePreserving_fst
  have hiX : Integrable X P := hx2.integrable (by norm_num)
  have hiY : Integrable Y P := hy2.integrable (by norm_num)
  have hX : Measurable X := (hF.comp measurable_fst).sub measurable_const
  have hY : Measurable Y := (hG.comp measurable_fst).sub measurable_const
  have hU : Measurable U := measurable_snd.sub measurable_const
  have hxmean : (∫ w,X w ∂P)=0 := by
    unfold X P
    rw [integral_fun_fst (fun ω=>F ω-m),integral_sub (hF2.integrable (by norm_num)) (integrable_const m),integral_const,hmean]
    simp
  have hymean : (∫ w,Y w ∂P)=0 := by
    unfold Y P
    rw [integral_fun_fst (fun ω=>G ω-(m+q)),integral_sub (hG2.integrable (by norm_num)) (integrable_const (m+q)),integral_const,hmean']
    simp
  have hU2 : Integrable (fun w=>(max 0 (U w))^2) P := by
    apply Integrable.of_mem_Icc 0 ((max 0 (1-q))^2)
      ((measurable_const.max hU).pow_const _).aemeasurable
    have hbound : ∀ᵐ w : (Site→ℝ)×ℝ ∂P,w.2≤1 :=
      measurePreserving_snd.quasiMeasurePreserving.ae (readableWeight_ae_upper μ hμ)
    filter_upwards [hbound] with w hw
    have H : max 0 (U w)≤max 0 (1-q) := max_le_max le_rfl (by dsimp [U]; linarith)
    exact ⟨sq_nonneg _,pow_le_pow_left₀ (le_max_left _ _) H _⟩
  have hshift : ∀ᵐ s : ℝ ∂volume,
    (∫ w : (Site→ℝ)×ℝ,leftInsertionGain q (s-m+F w.1) w.2 ∂P) ≤
      (∫ ω,max 0 (s-m-q+G ω) ∂iid μ)-(∫ ω,max 0 (s-m+F ω) ∂iid μ) := by
    have H := (measurePreserving_add_right (volume : Measure ℝ) (-m)).quasiMeasurePreserving.ae h
    simpa only [sub_eq_add_neg] using H
  have hins : ∀ᵐ s : ℝ ∂volume, (∫ w,insertionGain (U w) (X w) s ∂P)≤
      (∫ w,max 0 (s+Y w) ∂P)-(∫ w,max 0 (s+X w) ∂P) := by
    filter_upwards [hshift] with s hs
    have hL (w : (Site→ℝ)×ℝ) : insertionGain (U w) (X w) s=leftInsertionGain q (s-m+F w.1) w.2 := by
      unfold insertionGain leftInsertionGain U X
      rw [show s+(F w.1-m)=s-m+F w.1 by ring,show w.2-q+s+(F w.1-m)=w.2-q+(s-m+F w.1) by ring]
    have hY' (w : (Site→ℝ)×ℝ) : s+Y w=s-m-q+G w.1 := by unfold Y; ring
    have hX' (w : (Site→ℝ)×ℝ) : s+X w=s-m+F w.1 := by unfold X; ring
    simp_rw [hL,hY',hX']
    unfold P
    rw [integral_fun_fst (fun ω=>max 0 (s-m-q+G ω)),integral_fun_fst (fun ω=>max 0 (s-m+F ω))]
    simpa using hs
  have H := variance_increase_of_insertion P X Y U hX hY hU hiX hiY hxmean hymean
    hx2.integrable_sq hy2.integrable_sq hU2 hins
  unfold X Y U P at H
  rw [integral_fun_snd (fun t : ℝ=>(max 0 (t-q))^2),
    integral_fun_fst (fun ω=>(G ω-(m+q))^2),integral_fun_fst (fun ω=>(F ω-m)^2)] at H
  simpa using H

/-- Actual one-vertical-insertion centered second-moment increase for
the fixed iid Uniform law, not conditional on a comparison hypothesis. -/
theorem uniform_vertical_variance (v : ℝ) (hv : v∈Ioo (0:ℝ) 1) :
    ∃ B : BusemannField, Measurable B ∧ BusemannLimit uniformWeights v B ∧
      ∀ (r u : ℤ),0<r→0<u→
      let C := rightSource r u
      let p := label uniformWeights (deriv (simplex uniformWeights) v)
      let q := price uniformWeights p
      let m := -(p*C.1+q*C.2)
      (∫ t,(max 0 (t-q))^2 ∂uniformWeights)≤
        (∫ ω,(-B ω 0 (C+down)-(m+q))^2 ∂iid uniformWeights)-
        (∫ ω,(-B ω 0 C-m)^2 ∂iid uniformWeights) := by
  obtain ⟨B,hM,hB,_,H⟩ := uniform_vertical_stoploss v hv
  have hMom := uniform_Busemann_L2_mean v hv B hM hB
  refine ⟨B,hM,hB,?_⟩
  intro r u hr hu
  dsimp only
  let C := rightSource r u
  let p := label uniformWeights (deriv (simplex uniformWeights) v)
  let q := price uniformWeights p
  let m := -(p*C.1+q*C.2)
  let F (ω : Site→ℝ) := -B ω 0 C
  let G (ω : Site→ℝ) := -B ω 0 (C+down)
  have hmF : Measurable F :=
    ((measurable_pi_apply C).comp ((measurable_pi_apply (0:Site)).comp hM)).neg
  have hmG : Measurable G :=
    ((measurable_pi_apply (C+down)).comp ((measurable_pi_apply (0:Site)).comp hM)).neg
  obtain ⟨hF2,hEF⟩ := hMom 0 C
  obtain ⟨hG2,hEG⟩ := hMom 0 (C+down)
  have hE : (∫ ω,F ω ∂iid uniformWeights)=m := by unfold F; rw [integral_neg,hEF]; simp [m,p,q]
  have hE' : (∫ ω,G ω ∂iid uniformWeights)=m+q := by
    unfold G
    rw [integral_neg,hEG]
    simp [m,p,q,down]
    ring
  apply vertical_square_from_stoploss uniformWeights uniform_conditionB F G hmF hmG hF2.neg hG2.neg q m hE hE'
  simpa only [F,G,sub_eq_add_neg] using H r u hr hu

theorem uniform_vertical_variance_actual (v : ℝ) (hv : v∈Ioo (0:ℝ) 1) :
    ∃ B : BusemannField, Measurable B ∧ BusemannLimit uniformWeights v B ∧
      ∀ (r u : ℤ),0<r→0<u→
      let C := rightSource r u
      let q := price uniformWeights (label uniformWeights (deriv (simplex uniformWeights) v))
      (∫ t,(max 0 (t-q))^2 ∂uniformWeights)≤
        variance (fun ω=>B ω 0 (C+down)) (iid uniformWeights)-
        variance (fun ω=>B ω 0 C) (iid uniformWeights) := by
  obtain ⟨B,hM,hB,H⟩ := uniform_vertical_variance v hv
  refine ⟨B,hM,hB,?_⟩
  intro r u hr hu
  dsimp only
  let C := rightSource r u
  let p := label uniformWeights (deriv (simplex uniformWeights) v)
  let q := price uniformWeights p
  let m := -(p*C.1+q*C.2)
  have hm := uniform_Busemann_L2_mean v hv B hM hB
  obtain ⟨hi,hE⟩ := hm 0 C
  obtain ⟨hi',hE'⟩ := hm 0 (C+down)
  have ha : (∫ ω,B ω 0 C ∂iid uniformWeights)= -m := by simpa [m,p,q] using hE
  have ha' : (∫ ω,B ω 0 (C+down) ∂iid uniformWeights)= -(m+q) := by
    rw [hE']
    simp [m,p,q,down]
    ring
  have eC : variance (fun ω=>B ω 0 C) (iid uniformWeights)=
      ∫ ω,(-B ω 0 C-m)^2 ∂iid uniformWeights := by
    calc
      _ = variance (fun ω=> -B ω 0 C) (iid uniformWeights) := variance_fun_neg.symm
      _ = _ := by rw [variance_eq_integral (show AEMeasurable (fun ω=> -B ω 0 C) (iid uniformWeights) from hi.aemeasurable.neg),integral_neg,ha,neg_neg]
  have eC' : variance (fun ω=>B ω 0 (C+down)) (iid uniformWeights)=
      ∫ ω,(-B ω 0 (C+down)-(m+q))^2 ∂iid uniformWeights := by
    calc
      _ = variance (fun ω=> -B ω 0 (C+down)) (iid uniformWeights) := variance_fun_neg.symm
      _ = _ := by rw [variance_eq_integral (show AEMeasurable (fun ω=> -B ω 0 (C+down)) (iid uniformWeights) from hi'.aemeasurable.neg),integral_neg,ha',neg_neg]
  change (∫ t,(max 0 (t-q))^2 ∂uniformWeights)≤
    variance (fun ω=>B ω 0 (C+down)) (iid uniformWeights)-variance (fun ω=>B ω 0 C) (iid uniformWeights)
  rw [eC,eC']
  exact H r u hr hu

#print axioms uniform_vertical_variance
#print axioms uniform_vertical_variance_actual
end KpzJumpAudit
