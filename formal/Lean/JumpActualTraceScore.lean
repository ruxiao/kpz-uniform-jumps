import JumpActualWindowTrace

noncomputable section
open Classical MeasureTheory Set LPP.Stationary LPP.Profile
namespace KpzJumpAudit.FiniteLPP

/-- Centered score of the actual backward path, excluding its bottom
weight (arrival convention). It depends on realized iid weights and
the true unrestricted chain, not on an independent competitor. -/
def actualTraceScore (ω : Environment) (F : ℤ→Row) (b d : ℝ) (n : ℕ) (t x : ℤ) : ℝ :=
  (∑ j∈Finset.range n,ω (-(LPP.site (backTrace F j t x) (t-(j:ℤ)))))-
    b*n-d*((x:ℝ)-(backTrace F n t x:ℝ))

theorem actual_trace_value (ω : Environment) (F : ℤ→Row)
    (hF : ∀ t,F t=update (fun i=>ω (-(LPP.site i t))) (F (t-1))) (n : ℕ) (t x : ℤ) :
    F t x-F (t-(n:ℤ)) (backTrace F n t x)=
       ∑ j∈Finset.range n,ω (-(LPP.site (backTrace F j t x) (t-(j:ℤ)))) := by
  induction n with
  | zero=>simp [backTrace]
  | succ n ih=>
    rw [Finset.sum_range_succ,←ih,backTrace_succ_last]
    have HE : F (t-(n:ℤ)) (backTrace F n t x)=
      ω (-(LPP.site (backTrace F n t x) (t-(n:ℤ))))+
      F (t-(n:ℤ)-1) (rowParent (F (t-(n:ℤ)-1)) (backTrace F n t x)) := by
      rw [hF (t-(n:ℤ)),row_update_parent]
    rw [show t-((n+1:ℕ):ℤ)=t-(n:ℤ)-1 by push_cast;ring]
    linarith

theorem actual_trace_score_eq (ω : Environment) (F : ℤ→Row)
    (hF : ∀ t,F t=update (fun i=>ω (-(LPP.site i t))) (F (t-1))) (b d : ℝ) (n : ℕ) (t x : ℤ) :
    actualTraceScore ω F b d n t x=
      F t x-F (t-(n:ℤ)) (backTrace F n t x)-b*n-d*((x:ℝ)-(backTrace F n t x:ℝ)) := by
  unfold actualTraceScore
  rw [←actual_trace_value ω F hF n t x]

theorem actual_window_path_score (N : ℕ) (ω : Environment) (F : ℤ→Row)
    (hF : ∀ t,F t=update (fun i=>ω (-(LPP.site i t))) (F (t-1)))
    (b d : ℝ) (i n x : ℕ) (hn : n≤N) (hnx : n≤x) (hx : x+n≤N) :
    let Z := actualWindowInput F d i
    let a := winnerSegment Z (actualRect N ω) b d n x hn hx
    let p := winnerPath Z (actualRect N ω) b d n x hn hx
    prefixScore (Seg.env a (actualRect N ω)) b d p n=actualTraceScore ω F b d n n x := by
  dsimp only
  let Z := actualWindowInput F d i
  let a := winnerSegment Z (actualRect N ω) b d n x hn hx
  let p := winnerPath Z (actualRect N ω) b d n x hn hx
  have he := winnerPath_value Z (actualRect N ω) b d n x hn hx
  dsimp only at he
  have hV := actual_window_layer_value N ω F hF b d i n x hnx (by omega)
  have hB := actual_window_backChain N ω F hF b d i n x hnx (by omega) n le_rfl
  change (Seg.startPos a:ℤ)=backTrace F n n x at hB
  rw [actual_trace_score_eq ω F hF b d n n x,sub_self]
  change layerValue Z (rectWeight (actualRect N ω)) b d n x=Z (Seg.startPos a)+prefixScore (Seg.env a (actualRect N ω)) b d p n at he
  rw [hV] at he
  unfold Z actualWindowInput at he
  rw [hB] at he
  have he' : (Seg.startPos a:ℝ)=(backTrace F n n x:ℝ) := by exact_mod_cast hB
  rw [he'] at he
  change prefixScore (Seg.env a (actualRect N ω)) b d p n=F n x-F 0 (backTrace F n n x)-b*n-d*((((x:ℕ):ℤ):ℝ)-(backTrace F n n x:ℝ))
  push_cast
  calc
    _ = (F n x-F 0 i-d*((x:ℝ)-i)-b*n)-
        (F 0 (backTrace F n n x)-F 0 i-d*((backTrace F n n x:ℝ)-i)) := by
          rw [he];ring <;> rfl
    _ = _ := by ring

#print axioms actual_trace_score_eq
#print axioms actual_window_path_score
end KpzJumpAudit.FiniteLPP
