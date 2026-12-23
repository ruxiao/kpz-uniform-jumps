import JumpTerminalDifference

noncomputable section
open MeasureTheory Set Filter Topology Real LPP LPP.Shape LPP.Stationary LPP.Directional LPP.Landscape LPP.LowerTail
open scoped BigOperators
namespace KpzJumpAudit

theorem direction_sub_const {v : ℝ} {z : ℕ→Site} (hv : v∈Ioo (0:ℝ) 1)
    (hz : InDirection v z) (a : Site) : InDirection v (fun n=>z n-a) := by
  have hl := relativeLength_atTop hv hz a
  have hf := relative_fraction_tendsto hv hz a
  have H : ∀ᶠ n in atTop,lengthOne (z n-a)=(relativeLength a (z n):ℝ) := by
    filter_upwards [hz.eventually_le hv a] with n hn
    have h : 0≤layer (z n)-layer a := sub_nonneg.mpr (layer_mono hn)
    have he : (relativeLength a (z n):ℝ)=((layer (z n)-layer a:ℤ):ℝ) := by
      unfold relativeLength
      exact_mod_cast Int.toNat_of_nonneg h
    rw [he]
    simp only [lengthOne,Prod.fst_sub,Prod.snd_sub,Int.cast_sub,layer,Int.cast_add]
    rw [abs_of_nonneg (by exact_mod_cast sub_nonneg.mpr hn.1),
        abs_of_nonneg (by exact_mod_cast sub_nonneg.mpr hn.2)]
    ring
  refine ⟨((tendsto_natCast_atTop_atTop (R:=ℝ)).comp hl).congr' (H.mono fun _ h=>h.symm),?_⟩
  have he₂ := (tendsto_const_nhds (x:=(1:ℝ))).sub hf
  change Tendsto (fun n=>1-((z n).1-a.1:ℤ)/(relativeLength a (z n):ℝ)) atTop _ at he₂
  have HH := hf.prodMk_nhds he₂
  apply HH.congr'
  filter_upwards [H,hl.eventually (eventually_gt_atTop 0),hz.eventually_le hv a] with n h hn ha
  apply Prod.ext
  · simp only [Function.comp_apply,Prod.fst_sub]
    rw [h]
  · simp only [Function.comp_apply,Prod.snd_sub]
    rw [h]
    have hN : (relativeLength a (z n):ℝ)=((layer (z n)-layer a:ℤ):ℝ) := by
      unfold relativeLength
      exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.mpr (layer_mono ha))
    have hnr : (relativeLength a (z n):ℝ)≠0 := by exact_mod_cast hn.ne'
    field_simp
    rw [hN]
    simp [layer]
    ring

theorem max_difference_le_sum {I : Type*} [Fintype I] [Nonempty I]
    (f g : I→ℝ) (c : ℝ) :
    |Finset.univ.sup' Finset.univ_nonempty f-Finset.univ.sup' Finset.univ_nonempty g-c|≤
      ∑ i,|f i-g i-c| := by
  classical
  let S := ∑ i,|f i-g i-c|
  let F := Finset.univ.sup' Finset.univ_nonempty f
  let G := Finset.univ.sup' Finset.univ_nonempty g
  have hb (i : I) : |f i-g i-c|≤S :=
    Finset.single_le_sum (f:=fun i=>|f i-g i-c|) (fun i _=>abs_nonneg _) (Finset.mem_univ i)
  have hF : F≤G+c+S := Finset.sup'_le _ _ fun i hi=>by
    have h := (abs_le.mp (hb i)).2
    have H : g i≤G := Finset.le_sup' g hi
    linarith only [h,H]
  have hG : G≤F-c+S := Finset.sup'_le _ _ fun i hi=>by
    have h := (abs_le.mp (hb i)).1
    have H : f i≤F := Finset.le_sup' f hi
    linarith only [h,H]
  exact abs_le.mpr ⟨by linarith only [hG],by linarith only [hF]⟩

def finitePricedMax {I : Type*} [Fintype I] [Nonempty I]
    (a : I→Site) (price : I→ℝ) (ω : Environment) (z : Site) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i=>price i+passageTo ω (a i) z)

theorem finitePricedMax_measurable {I : Type*} [Fintype I] [Nonempty I]
    (a : I→Site) (price : I→ℝ) (z : Site) :
    Measurable (fun ω=>finitePricedMax a price ω z) := by
  have H := Finset.measurable_sup' (s:=(Finset.univ : Finset I)) Finset.univ_nonempty
    (f:=fun i ω=>price i+passageTo ω (a i) z)
    (fun i _=>measurable_const.add (passageTo_measurable (a i) z))
  convert H using 1
  funext ω
  unfold finitePricedMax
  rw [Finset.sup'_apply]

/-- Every finite priced maximum has the same reflected terminal
increment in L1. No uniform-in-source-set claim is made. -/
theorem terminal_max_L1 {I : Type*} [Fintype I] [Nonempty I] (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : ConditionB μ) (B : BusemannField) (hB : Measurable B)
    (hiB : Integrable (terminalLead B) (iid μ))
    (a : I→Site) (price : I→ℝ) (z : ℕ→Site)
    (hreach : ∀ i,∀ᶠ n in atTop,a i≤z n-(0,1))
    (hL1 : ∀ i,Tendsto (fun n=>∫ ω,|passageError B 0 (0,1) (z n-a i) ω| ∂iid μ) atTop (𝓝 0)) :
    Tendsto (fun n=>∫ ω,|finitePricedMax a price ω (z n)-finitePricedMax a price ω (z n-(0,1))-
      terminalLead B (halfTurn (z n) ω)| ∂iid μ) atTop (𝓝 0) := by
  let f (i : I) (n : ℕ) (ω : Environment) := |passageTo ω (a i) (z n)-passageTo ω (a i) (z n-(0,1))-terminalLead B (halfTurn (z n) ω)|
  have hli (i : I) := terminal_single_L1 μ hμ B hB (a i) z (hreach i) (hL1 i)
  have hm (n : ℕ) : Measurable (fun ω=>terminalLead B (halfTurn (z n) ω)) :=
    (((measurable_pi_apply (0,1)).comp ((measurable_pi_apply (0:Site)).comp hB)).add
      (measurable_pi_apply (0,1))).sub (measurable_pi_apply 0) |>.comp (iid_halfTurn μ (z n)).measurable
  have hiF (i : I) (n : ℕ) : Integrable (f i n) (iid μ) :=
    (((passageTo_integrable μ hμ (a i) (z n)).sub (passageTo_integrable μ hμ (a i) (z n-(0,1)))).sub
      ((iid_halfTurn μ (z n)).integrable_comp_of_integrable hiB)).abs
  have Hsum := tendsto_finsetSum (Finset.univ : Finset I) (f:=fun i n=>∫ ω,f i n ω ∂iid μ)
      (a:=fun _=> (0:ℝ)) (fun i _=>hli i)
  simp only [Finset.sum_const_zero] at Hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds Hsum
    (Eventually.of_forall fun _=>integral_nonneg fun _=>abs_nonneg _) ?_
  apply Eventually.of_forall
  intro n
  let R (ω : Environment) := |finitePricedMax a price ω (z n)-finitePricedMax a price ω (z n-(0,1))-
    terminalLead B (halfTurn (z n) ω)|
  have hpoint (ω : Environment) : R ω≤∑ i,f i n ω := by
    have H := max_difference_le_sum (fun i=>price i+passageTo ω (a i) (z n))
      (fun i=>price i+passageTo ω (a i) (z n-(0,1))) (terminalLead B (halfTurn (z n) ω))
    simpa [R,finitePricedMax,f,add_sub_add_left_eq_sub] using H
  have hmR : Measurable R := continuous_abs.measurable.comp
    (((finitePricedMax_measurable a price (z n)).sub (finitePricedMax_measurable a price (z n-(0,1)))).sub (hm n))
  have hiSum : Integrable (fun ω=>∑ i,f i n ω) (iid μ) :=
    integrable_finsetSum _ (fun i _=>hiF i n)
  have hiR : Integrable R (iid μ) := hiSum.mono' hmR.aestronglyMeasurable
    (ae_of_all _ fun ω=>by simpa [Real.norm_eq_abs,R,abs_abs] using hpoint ω)
  rw [←integral_finsetSum _ (fun i _=>hiF i n)]
  exact integral_mono hiR hiSum hpoint

#print axioms direction_sub_const
#print axioms terminal_max_L1
end KpzJumpAudit
