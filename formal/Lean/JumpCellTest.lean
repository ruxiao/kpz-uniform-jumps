import JumpCellLeft
import JumpTestBKR

noncomputable section
open MeasureTheory Set LPP.Shape
namespace KpzJumpAudit.FiniteLPP

/-- Explicit small-probability cell test of §13.1. The moving cell
has width 8qW; its lower edge is l+2W. A finite ambient array can be
translated/padded so all tested starts and their possible attachments
lie inside. The event contains high score or a long right/left segment
with score at least the negative threshold. -/
theorem conditionB_cellTest_bound (N T l q : ℕ) (hT : 0<T) (hq : 2≤q)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : LPP.ConditionB μ)
    (d K η : ℝ) (hK : 3≤K) (hη : 8<η) (hz : 4*(K+1)≤η/2)
    (hN : let b := LPP.Landscape.intercept (simplex μ) d
      l+T+16*(q*timeWidth T (μ : Measure ℝᵒᵈ) b d K)≤N) :
    let b := LPP.Landscape.intercept (simplex μ) d
    let A := timeScale T (μ : Measure ℝᵒᵈ) b d
    let W := timeWidth T (μ : Measure ℝᵒᵈ) b d K
    let c := preferredPos T (μ : Measure ℝᵒᵈ) b d
    let v := (c:ℝ)/T
    let P (a : Segment N) := Seg.endTime a≤T ∧ T≤Seg.startPos a ∧ Seg.startPos a+T≤N ∧
      (l:ℝ)+2*W≤movingStart v a ∧ movingStart v a≤(l:ℝ)+2*W+8*q*W
    let E := segEvent N P b d (η*A) ∪
      (segEvent N (fun a => P a ∧ 8*(q:ℝ)*W≤movingDisp v a) b d (-(η*A)) ∪
       segEvent N (fun a => P a ∧ movingDisp v a≤ -(8*(q:ℝ)*W)) b d (-(η*A)))
    let C := Real.exp (1/2)*4*(23+|b|+|d|)
    (Measure.infinitePi (fun _ : Site N => (μ : Measure ℝᵒᵈ))).real E ≤
      4*((16*q:ℕ)*(8/(η/2))) +
      2*(4*(16*(2*(q*(8/(η/2))+2*(C*(4*(η+4+2+η/2)+8))/((K-1)*(4*q))+
        Real.sqrt (64*C/((K-1)*(4*q))))))) := by
  let hd : IsProbabilityMeasure (μ : Measure ℝᵒᵈ) := inferInstanceAs (IsProbabilityMeasure μ)
  dsimp only at hN ⊢
  let b := LPP.Landscape.intercept (simplex μ) d
  let A := timeScale T (μ : Measure ℝᵒᵈ) b d
  let W := timeWidth T (μ : Measure ℝᵒᵈ) b d K
  let c := preferredPos T (μ : Measure ℝᵒᵈ) b d
  let C := Real.exp (1/2)*4*(23+|b|+|d|)
  let v := (c:ℝ)/T
  let R := 8*(q:ℝ)*W
  let L := (l:ℝ)+2*W
  let U := L+R
  let P (a : Segment N) := Seg.endTime a≤T ∧ T≤Seg.startPos a ∧ Seg.startPos a+T≤N ∧
    L≤movingStart v a ∧ movingStart v a≤U
  let Qr (a : Segment N) := P a ∧ R≤movingDisp v a
  let Ql (a : Segment N) := P a ∧ movingDisp v a≤ -R
  let M := Measure.infinitePi (fun _ : Site N => (μ : Measure ℝᵒᵈ))
  let H := 4*((16*q:ℕ)*(8/(η/2)))
  let B := 4*(16*(2*(q*(8/(η/2))+2*(C*(4*(η+4+2+η/2)+8))/((K-1)*(4*q))+
    Real.sqrt (64*C/((K-1)*(4*q))))))
  change M.real (segEvent N P b d (η*A) ∪
    (segEvent N Qr b d (-(η*A)) ∪ segEvent N Ql b d (-(η*A))))≤H+2*B
  have hμ' : ∀ᵐ w ∂(μ : Measure ℝᵒᵈ),0≤OrderDual.ofDual w ∧ OrderDual.ofDual w≤1 := by
    change ∀ᵐ w ∂μ, w∈Icc (0:ℝ) 1
    rw [← hμ.support];exact Measure.support_mem_ae
  have hW : 0<W := @timeWidth_pos T (μ : Measure ℝᵒᵈ) hd hμ' b d K (by linarith)
  have hA : 0<A := (by norm_num : (0:ℝ)<1).trans_le (timeScale_ge_one T _ b d)
  have hq' : (2:ℝ)≤q := by exact_mod_cast hq
  let m := q*W-1
  let m' := 16*(q*W)-1
  have hqW : 0<q*W := Nat.mul_pos (by omega) hW
  have hm : m+1=q*W := by dsimp [m];omega
  have hm' : m'+1=(16*q)*W := by dsimp [m'];rw [mul_assoc];omega
  have hN' : l+T+16*(m+1)≤N := by rw [hm];exact hN
  have hN'' : l+T+m'≤N := by dsimp [m'];omega
  have hTN : T≤N := by omega
  have hW' : (0:ℝ)<W := by exact_mod_cast hW
  have hml : (m:ℝ)≤q*W := by exact_mod_cast (show m≤q*W by omega)
  have hml' : ((m'+1:ℕ):ℝ)=16*(q:ℝ)*W := by exact_mod_cast hm'
  have hpadding (a : Segment N) (ha : P a) : Seg.endTime a≤T ∧ T≤Seg.startPos a ∧ Seg.startPos a+T≤N :=
    ⟨ha.1,ha.2.1,ha.2.2.1⟩
  have hgeom (a : Segment N) (ha : P a) : L≤movingStart v a ∧ movingStart v a≤U := ha.2.2.2
  have hleft : (l:ℝ)≤L-2*W := by unfold L;ring_nf;exact le_rfl
  have hright : U+2*W<(l:ℝ)+16*(m+1) := by
    rw [show (m:ℝ)+1=(q:ℝ)*W by exact_mod_cast hm]
    unfold U L R
    nlinarith only [mul_nonneg (show 0≤(q:ℝ)-2 by linarith) hW'.le,hW']
  have hright' : U+2*W≤(l:ℝ)+m' := by
    have h1 : (m':ℝ)+1=16*(q:ℝ)*W := by exact_mod_cast hm'
    unfold U L R
    have hW1 : 1≤(W:ℝ) := by exact_mod_cast (show 1≤W by omega)
    nlinarith only [mul_nonneg (show 0≤(q:ℝ)-2 by linarith) hW'.le,hW1,h1]
  have hH : (η/2)*A<η*A-4*A := by nlinarith only [mul_lt_mul_of_pos_right hη hA]
  have high := @cellHigh_probability N T l m' (16*q) hT hN'' (μ : Measure ℝᵒᵈ) hd hμ'
    b d K (η/2) (η*A) L U hK hz (conditionB_nonpositive_all μ hμ d) hm'.le hH hleft hright' P hpadding hgeom
  have hhigh : M.real (segEvent N P b d (η*A))≤H := high
  have hconst : 0≤B := by
    have hk1 : 0<K-1 := by linarith
    have hη1 : 0<η := by linarith
    unfold B C
    positivity
  have hRight : M.real (segEvent N Qr b d (-(η*A)))≤B := by
    by_cases hf : c+4*q*W≤T
    · let f : Fin (T+1) := ⟨c+4*q*W,by omega⟩
      have hf' : (4*(q:ℝ))*(W:ℝ)≤(f.val:ℝ)-c := by
        have h : (f.val:ℝ)=(c:ℝ)+4*(q:ℝ)*W := by exact_mod_cast (show f.val=c+4*q*W from rfl)
        linarith only [h]
      have hfar : (m:ℝ)+f.val≤(c:ℝ)+R-4*W := by
        have h : (f.val:ℝ)=(c:ℝ)+4*(q:ℝ)*W := by exact_mod_cast (show f.val=c+4*q*W from rfl)
        unfold R
        nlinarith only [h,hml,mul_nonneg (show 0≤(q:ℝ)-2 by linarith) hW'.le,hW']
      exact conditionB_cellRight_probability N T l m 16 q hT hN' f μ hμ d K (η/2) η (4*q) R L U hK hz
        (by linarith) (by linarith) hm.le hf' hfar hleft hright Qr
        (fun a ha => hpadding a ha.1) (fun a ha => ⟨(hgeom a ha.1).1,(hgeom a ha.1).2,ha.2⟩)
    · have hp := @doubleExtension_probability N T hTN (μ : Measure ℝᵒᵈ) hd hμ' b d (-(η*A)) Qr
        (fun a ha => hpadding a ha.1)
      have hempty : segEvent N (backwardP N (μ : Measure ℝᵒᵈ) b d (forwardP N T (μ : Measure ℝᵒᵈ) b d Qr)) b d
          (-(η*A)-4*A)=∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro x hx
        obtain ⟨a,ha,_⟩ := hx
        obtain ⟨s,hs,ht,hend,_,hdisp⟩ := @doubleExtension_geometry N T hT hTN (μ : Measure ℝᵒᵈ) hd hμ' b d K hK Qr
          (fun a ha => hpadding a ha.1) a ha
        have hlen : Seg.len a=T := by unfold Seg.endTime at hend;omega
        have he : movingDisp v a=(Seg.disp a:ℝ)-c := by unfold movingDisp v;rw [hlen,div_mul_cancel₀ _ (by exact_mod_cast (Nat.ne_of_gt hT))]
        change |movingDisp v a-movingDisp v s|≤_ at hdisp
        rw [he,abs_le] at hdisp
        have hR := hs.2
        change R≤movingDisp v s at hR
        have hb : Seg.disp a≤T := (Seg.dispBound a).trans_eq hlen
        have hb' : (Seg.disp a:ℝ)≤T := by exact_mod_cast hb
        have hf' : (T:ℝ)<(c:ℝ)+4*(q:ℝ)*W := by exact_mod_cast (lt_of_not_ge hf)
        unfold R at hR
        nlinarith only [hdisp.1,hR,hb',hf',mul_nonneg (show 0≤(q:ℝ)-2 by linarith) hW'.le,hW']
      rw [hempty,measureReal_empty,mul_zero] at hp
      exact hp.trans hconst
  have hLeft : M.real (segEvent N Ql b d (-(η*A)))≤B := by
    by_cases hf : 4*q*W≤c
    · let f : Fin (T+1) := ⟨c-4*q*W,by have := preferredPos_le T (μ : Measure ℝᵒᵈ) b d;omega⟩
      have hfe : (f.val:ℝ)=(c:ℝ)-4*(q:ℝ)*W := by
        change ((c-4*q*W:ℕ):ℝ)=_
        rw [Nat.cast_sub hf]
        push_cast
        ring
      have hf' : (4*(q:ℝ))*(W:ℝ)≤(c:ℝ)-f.val := by linarith only [hfe]
      have hfar : (m:ℝ)+(c:ℝ)-R+4*W≤f.val := by
        unfold R
        nlinarith only [hfe,hml,mul_nonneg (show 0≤(q:ℝ)-2 by linarith) hW'.le,hW']
      exact conditionB_cellLeft_probability N T l m 16 q hT hN' f μ hμ d K (η/2) η (4*q) R L U hK hz
        (by linarith) (by linarith) hm.le hf' hfar hleft hright Ql
        (fun a ha => hpadding a ha.1) (fun a ha => ⟨(hgeom a ha.1).1,(hgeom a ha.1).2,ha.2⟩)
    · have hp := @doubleExtension_probability N T hTN (μ : Measure ℝᵒᵈ) hd hμ' b d (-(η*A)) Ql
        (fun a ha => hpadding a ha.1)
      have hempty : segEvent N (backwardP N (μ : Measure ℝᵒᵈ) b d (forwardP N T (μ : Measure ℝᵒᵈ) b d Ql)) b d
          (-(η*A)-4*A)=∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro x hx
        obtain ⟨a,ha,_⟩ := hx
        obtain ⟨s,hs,ht,hend,_,hdisp⟩ := @doubleExtension_geometry N T hT hTN (μ : Measure ℝᵒᵈ) hd hμ' b d K hK Ql
          (fun a ha => hpadding a ha.1) a ha
        have hlen : Seg.len a=T := by unfold Seg.endTime at hend;omega
        have he : movingDisp v a=(Seg.disp a:ℝ)-c := by unfold movingDisp v;rw [hlen,div_mul_cancel₀ _ (by exact_mod_cast (Nat.ne_of_gt hT))]
        change |movingDisp v a-movingDisp v s|≤_ at hdisp
        rw [he,abs_le] at hdisp
        have hR := hs.2
        change movingDisp v s≤ -R at hR
        have hb' : 0≤(Seg.disp a:ℝ) := Nat.cast_nonneg _
        have hf' : (c:ℝ)<4*(q:ℝ)*W := by exact_mod_cast (lt_of_not_ge hf)
        unfold R at hR
        nlinarith only [hdisp.2,hR,hb',hf',mul_nonneg (show 0≤(q:ℝ)-2 by linarith) hW'.le,hW']
      rw [hempty,measureReal_empty,mul_zero] at hp
      exact hp.trans hconst
  have hsum1 := measureReal_union_le (μ := M) (segEvent N Qr b d (-(η*A))) (segEvent N Ql b d (-(η*A)))
  have hsum2 := measureReal_union_le (μ := M) (segEvent N P b d (η*A)) (segEvent N Qr b d (-(η*A)) ∪ segEvent N Ql b d (-(η*A)))
  linarith only [hhigh,hRight,hLeft,hsum1,hsum2]

#print axioms conditionB_cellTest_bound
end KpzJumpAudit.FiniteLPP
