import JumpFiniteConeCompare
import LPP.Shape.EntropyPath

noncomputable section
open Classical MeasureTheory Set ProbabilityTheory Filter LPP LPP.Shape LPP.Directional LPP.Landscape LPP.LowerTail
namespace KpzJumpAudit

def leftInsertionGain (q y u : ℝ) : ℝ :=
  if y≤0 then max 0 (u-q+y) else 0

theorem leftInsertionGain_measurable (q : ℝ) :
    Measurable (fun w : ℝ×ℝ=>leftInsertionGain q w.1 w.2) :=
  Measurable.ite (measurableSet_le measurable_fst measurable_const)
    (measurable_const.max ((measurable_snd.sub measurable_const).add measurable_fst)) measurable_const

theorem leftInsertionGain_bound (q y u : ℝ) (hu : u≤1) :
    leftInsertionGain q y u∈Icc 0 (max 0 (1-q)) := by
  unfold leftInsertionGain
  split
  · rename_i hy
    exact ⟨le_max_left _ _,max_le_max le_rfl (by linarith)⟩
  · exact ⟨le_rfl,le_max_left _ _⟩

theorem readableWeight_ae_upper (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : ConditionB μ) :
    ∀ᵐ u ∂μ,u≤1 := by
  let F : (Site→ℝ)→ℝ := fun ω=>ω (0:Site)
  have hf : MeasurePreserving F (iid μ) μ :=
    measurePreserving_eval_infinitePi (fun _ : Site=>μ) (0:Site)
  rw [←hf.map_eq,ae_map_iff hf.measurable.aemeasurable (p:=fun u : ℝ=>u≤1) (measurableSet_le measurable_id measurable_const)]
  exact hμ.ae_weights.mono (fun _ hw=>(hw 0).2)

theorem independent_gain_integral_eq {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (Q : Measure Ω') (μ : Measure ℝ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure μ]
    (Y U : Ω→ℝ) (Y' : Ω'→ℝ) (hY : Measurable Y) (hU : MeasurePreserving U P μ)
    (hY' : Measurable Y') (hind : IndepFun Y U P)
    (hdis : P.map Y=Q.map Y') (g : ℝ×ℝ→ℝ) (hg : Measurable g) :
    (∫ w,g (Y w,U w) ∂P)=(∫ w : Ω'×ℝ,g (Y' w.1,w.2) ∂Q.prod μ) := by
  have H : MeasurePreserving (fun w=>(Y w,U w)) P ((Q.map Y').prod μ) := by
    refine ⟨hY.prodMk hU.measurable,?_⟩
    rw [hind.map_prod_eq_prod_map_map hY.aemeasurable hU.measurable.aemeasurable,hdis,hU.map_eq]
  have H' : MeasurePreserving (fun w : Ω'×ℝ=>(Y' w.1,w.2)) (Q.prod μ) ((Q.map Y').prod μ) := by
    refine ⟨(hY'.comp measurable_fst).prodMk measurable_snd,?_⟩
    change Measure.map (Prod.map Y' (id : ℝ→ℝ)) (Q.prod μ)=(Q.map Y').prod μ
    rw [←Measure.map_prod_map Q μ hY' measurable_id,Measure.map_id]
  have hm : AEStronglyMeasurable g (P.map (fun w=>(Y w,U w))) := hg.aestronglyMeasurable
  have hm' : AEStronglyMeasurable g ((Q.prod μ).map (fun w : Ω'×ℝ=>(Y' w.1,w.2))) :=
    hg.aestronglyMeasurable
  calc
    _ = ∫ w,g w ∂(Q.map Y').prod μ := by
      rw [← integral_map H.measurable.aemeasurable hm,H.map_eq]
    _ = _ := by
      rw [← integral_map H'.measurable.aemeasurable hm',H'.map_eq]

theorem twoPriced_eq_maxBool (ω : Site→ℝ) (p : ℝ) (C z : Site) :
    twoPriced ω p C z=
      finitePricedMax (fun i : Bool=>if i then C else 0) (fun i=>if i then p else 0) ω z := by
  unfold twoPriced finitePricedMax
  apply le_antisymm
  · apply max_le
    · have H := Finset.le_sup' (s:=(Finset.univ : Finset Bool))
        (fun i=> (if i then p else 0)+passageTo ω (if i then C else 0) z)
        (Finset.mem_univ false)
      simpa using H
    · have H := Finset.le_sup' (s:=(Finset.univ : Finset Bool))
        (fun i=> (if i then p else 0)+passageTo ω (if i then C else 0) z)
        (Finset.mem_univ true)
      simpa using H
  · apply Finset.sup'_le
    intro i _
    cases i <;> simp

theorem twoPriced_integrable (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : ConditionB μ)
    (p : ℝ) (C z : Site) : Integrable (fun ω=>twoPriced ω p C z) (iid μ) := by
  simp_rw [twoPriced_eq_maxBool]
  exact finitePricedMax_integrable μ hμ _ _ _

theorem twoPriced_margin_identity (ω : Site→ℝ) (p : ℝ) (C z : Site) :
    twoPriced ω p C z=passageTo ω 0 z+max 0 (margin ω p C z) := by
  unfold twoPriced margin
  by_cases h : p+passageTo ω C z≤passageTo ω 0 z
  · rw [max_eq_left h,max_eq_left (by linarith),add_zero]
  · rw [max_eq_right (le_of_not_ge h),max_eq_right (by linarith)]
    ring

#print axioms independent_gain_integral_eq
#print axioms twoPriced_eq_maxBool
end KpzJumpAudit
