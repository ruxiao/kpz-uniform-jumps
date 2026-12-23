import JumpSegmentGrid

noncomputable section
open MeasureTheory Set LPP.Shape
namespace KpzJumpAudit.FiniteLPP

/-- Rightward displacement part of the arbitrary-time cell test. A
padded starting interval is covered by J coarse grid blocks, each
with at most k width-W windows. All starting and terminal sites
remain adaptive in the actual common product environment. -/
theorem conditionB_cellRight_probability (N T l m J k : ℕ) (hT : 0<T)
    (hN : l+T+J*(m+1)≤N) (f : Fin (T+1))
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : LPP.ConditionB μ)
    (d K z η D R L U : ℝ) (hK : 3≤K) (hz : 4*(K+1)≤z) (hη : 0≤η) (hD : 1≤D)
    (hm : let b := LPP.Landscape.intercept (simplex μ) d
      m+1≤k*timeWidth T (μ : Measure ℝᵒᵈ) b d K)
    (hf : let b := LPP.Landscape.intercept (simplex μ) d
      D*(timeWidth T (μ : Measure ℝᵒᵈ) b d K:ℝ)≤f.val-preferredPos T (μ : Measure ℝᵒᵈ) b d)
    (hfar : let b := LPP.Landscape.intercept (simplex μ) d
      (m:ℝ)+f.val≤(preferredPos T (μ : Measure ℝᵒᵈ) b d:ℝ)+R-4*(timeWidth T (μ : Measure ℝᵒᵈ) b d K:ℝ))
    (hl : let b := LPP.Landscape.intercept (simplex μ) d
      (l:ℝ)≤L-2*(timeWidth T (μ : Measure ℝᵒᵈ) b d K:ℝ))
    (hr : let b := LPP.Landscape.intercept (simplex μ) d
      U+2*(timeWidth T (μ : Measure ℝᵒᵈ) b d K:ℝ)<(l:ℝ)+J*(m+1))
    (P : Segment N → Prop)
    (hpad : ∀ a,P a → Seg.endTime a≤T ∧ T≤Seg.startPos a ∧ Seg.startPos a+T≤N)
    (hgeom : let b := LPP.Landscape.intercept (simplex μ) d
      let v := (preferredPos T (μ : Measure ℝᵒᵈ) b d:ℝ)/T
      ∀ a,P a → L≤movingStart v a ∧ movingStart v a≤U ∧ R≤movingDisp v a) :
    let b := LPP.Landscape.intercept (simplex μ) d
    let A := timeScale T (μ : Measure ℝᵒᵈ) b d
    let C := Real.exp (1/2)*4*(23+|b|+|d|)
    (Measure.infinitePi (fun _ : Site N => (μ : Measure ℝᵒᵈ))).real (segEvent N P b d (-(η*A))) ≤
      4*(J*(2*(k*(8/z)+2*(C*(4*(η+4+2+z)+8))/((K-1)*D)+Real.sqrt (64*C/((K-1)*D))))) := by
  let hd : IsProbabilityMeasure (μ : Measure ℝᵒᵈ) := inferInstanceAs (IsProbabilityMeasure μ)
  dsimp only at hm hf hfar hl hr hgeom ⊢
  let b := LPP.Landscape.intercept (simplex μ) d
  let A := timeScale T (μ : Measure ℝᵒᵈ) b d
  let C := Real.exp (1/2)*4*(23+|b|+|d|)
  let v := (preferredPos T (μ : Measure ℝᵒᵈ) b d:ℝ)/T
  let B := 2*(k*(8/z)+2*(C*(4*(η+4+2+z)+8))/((K-1)*D)+Real.sqrt (64*C/((K-1)*D)))
  have hμ' : ∀ᵐ w ∂(μ : Measure ℝᵒᵈ),0≤OrderDual.ofDual w ∧ OrderDual.ofDual w≤1 := by
    change ∀ᵐ w ∂μ, w∈Icc (0:ℝ) 1
    rw [← hμ.support];exact Measure.support_mem_ae
  have hTN : T≤N := by omega
  let Q := backwardP N (μ : Measure ℝᵒᵈ) b d (forwardP N T (μ : Measure ℝᵒᵈ) b d P)
  have h1 := @doubleExtension_probability N T hTN (μ : Measure ℝᵒᵈ) hd hμ' b d (-(η*A)) P hpad
  have he : -(η*A)-4*A = -((η+4)*A) := by ring
  rw [he] at h1
  have hQ (a : Segment N) (ha : Q a) :
      Seg.startTime a=0 ∧ Seg.len a=T ∧ l≤Seg.startPos a ∧ Seg.startPos a<l+J*(m+1) ∧
      m+f.val≤Seg.disp a := by
    obtain ⟨s,hs,ht,hend,hmove,hdisp⟩ := @doubleExtension_geometry N T hT hTN (μ : Measure ℝᵒᵈ) hd hμ' b d K hK P hpad a ha
    obtain ⟨hL,hU,hR⟩ := hgeom s hs
    have hlen : Seg.len a=T := by unfold Seg.endTime at hend;omega
    have he1 : movingStart v a=(Seg.startPos a:ℝ) := by simp [movingStart,ht]
    have he2 : movingDisp v a=(Seg.disp a:ℝ)-preferredPos T (μ : Measure ℝᵒᵈ) b d := by
      unfold movingDisp v
      rw [hlen,div_mul_cancel₀ _ (by exact_mod_cast (Nat.ne_of_gt hT))]
    change |movingStart v a-movingStart v s|≤_ at hmove
    change |movingDisp v a-movingDisp v s|≤_ at hdisp
    rw [he1,abs_le] at hmove
    rw [he2,abs_le] at hdisp
    change (l:ℝ)≤L-2*(timeWidth T (μ : Measure ℝᵒᵈ) b d K:ℝ) at hl
    change U+2*(timeWidth T (μ : Measure ℝᵒᵈ) b d K:ℝ)<(l:ℝ)+J*(m+1) at hr
    change (m:ℝ)+f.val≤(preferredPos T (μ : Measure ℝᵒᵈ) b d:ℝ)+R-4*(timeWidth T (μ : Measure ℝᵒᵈ) b d K:ℝ) at hfar
    refine ⟨ht,hlen,?_,?_,?_⟩
    · exact_mod_cast (show (l:ℝ)≤Seg.startPos a by linarith only [hl,hmove.1,hL])
    · exact_mod_cast (show (Seg.startPos a:ℝ)<(l:ℝ)+J*(m+1) by linarith only [hr,hmove.2,hU])
    · exact_mod_cast (show (m:ℝ)+f.val≤Seg.disp a by linarith only [hfar,hdisp.1,hR])
  have hdblock (j : Fin J) : l+j.val*(m+1)+T+m≤N := by
    have h := Nat.mul_le_mul_right (m+1) j.isLt
    rw [Nat.succ_mul] at h
    omega
  have hbound (j : Fin J) :
      (Measure.infinitePi (fun _ : Site N => (μ : Measure ℝᵒᵈ))).real
        (segEvent N (gridBlock N l m j.val Q) b d (-((η+4)*A)))≤B := by
    have h2 := @fullSegment_right_bound N T (l+j.val*(m+1)) m (hdblock j)
      (μ : Measure ℝᵒᵈ) hd f b d ((η+4)*A) (gridBlock N l m j.val Q) (fun a ha => by
      obtain ⟨hstart,hlen,_,_,hR⟩ := hQ a ha.1
      exact ⟨hstart,hlen,ha.2.1,ha.2.2,hR⟩)
    exact h2.trans (conditionB_slabRight_probability T m k f μ hμ d (η+4) D K z
      (by linarith) hD hK hz hm hf)
  have h3 := @segEvent_grid_bound N l m J (μ : Measure ℝᵒᵈ) hd b d (-((η+4)*A)) B Q
    (fun a ha => ⟨(hQ a ha).2.2.1,(hQ a ha).2.2.2.1⟩) hbound
  change _ ≤ 4*(J*B)
  exact h1.trans (by gcongr)

#print axioms conditionB_cellRight_probability
end KpzJumpAudit.FiniteLPP
