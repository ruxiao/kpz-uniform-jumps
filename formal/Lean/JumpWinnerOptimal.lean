import JumpActualWinner

noncomputable section
open Classical MeasureTheory Set
namespace KpzJumpAudit.FiniteLPP

def Seg.globalPos {N : ℕ} (a : Segment N)
    (p : Path (Seg.len a) ⟨Seg.disp a,by have := Seg.dispBound a;omega⟩) (t : ℕ) : ℕ :=
  Seg.startPos a+(vertex p t).2.val

/-- Every concrete initial-to-terminal path is dominated by the
Bellman dynamic value computed on exactly the same finite array. -/
theorem Seg.initial_path_dominated {N : ℕ} (a : Segment N)
    (p : Path (Seg.len a) ⟨Seg.disp a,by have := Seg.dispBound a;omega⟩)
    (h0 : Seg.startTime a=0) (Z : ℕ→ℝ) (ω : Site N→ℝᵒᵈ) (b d : ℝ) :
    Z (Seg.startPos a)+prefixScore (Seg.env a ω) b d p (Seg.len a)≤
      layerValue Z (rectWeight ω) b d (Seg.len a) (Seg.endPos a) := by
  let n := Seg.len a
  let X := Seg.globalPos a p
  have hstep (t : ℕ) (ht : t<n) : X t≤X (t+1) ∧ X (t+1)≤X t+1 := by
    have h := vertex_step p t ht
    unfold X Seg.globalPos
    omega
  have h := layerValue_dominates Z (rectWeight ω) b d n X hstep
  have hX0 : X 0=Seg.startPos a := by unfold X Seg.globalPos;rw [vertex_start_x];omega
  have hXn : X n=Seg.endPos a := by
    unfold X Seg.globalPos Seg.endPos
    have he := vertex_after_end p n le_rfl
    rw [he]
  rw [hX0,hXn] at h
  have hsum : (∑ j∈Finset.range n,(rectWeight ω (j+1) (X (j+1))-b-d*((X (j+1):ℝ)-X j)))=
      prefixScore (Seg.env a ω) b d p n := by
    unfold prefixScore
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have hpos : X (j+1)≤N := by
      have h := vertex_x_le_time p (j+1) (by omega)
      have hb := Seg.spaceBound a
      unfold X Seg.globalPos
      omega
    have ht : j+1≤N := by have hb := Seg.timeBound a;omega
    have hw : rectWeight ω (j+1) (X (j+1))=OrderDual.ofDual (Seg.env a ω (vertex p (j+1))) := by
      unfold rectWeight Seg.env
      congr 1
      congr 1
      apply Prod.ext <;> apply Fin.ext
      · change min (j+1) N=Seg.startTime a+min (j+1) n
        rw [min_eq_left ht,min_eq_left (by omega : j+1≤n),h0]
        omega
      · change min (X (j+1)) N=_
        rw [min_eq_left hpos]
        rfl
    unfold stepScore
    rw [hw]
    have hd : (X (j+1):ℝ)-X j=((vertex p (j+1)).2.val:ℝ)-(vertex p j).2.val := by unfold X Seg.globalPos;push_cast;ring
    rw [hd]
  rw [hsum] at h
  exact h

/-- The path obtained from the common tie-broken predecessor map is
an actual winner for arbitrary initial profile Z. -/
theorem winnerPath_optimal {N : ℕ} (Z : ℕ→ℝ) (ω : Site N→ℝᵒᵈ) (b d : ℝ) (n x : ℕ)
    (hn : n≤N) (hx : x+n≤N) (a : Segment N)
    (p : Path (Seg.len a) ⟨Seg.disp a,by have := Seg.dispBound a;omega⟩)
    (h0 : Seg.startTime a=0) (ht : Seg.len a=n) (he : Seg.endPos a=x) :
    let c := winnerSegment Z ω b d n x hn hx
    Z (Seg.startPos a)+prefixScore (Seg.env a ω) b d p (Seg.len a)≤
      Z (Seg.startPos c)+prefixScore (Seg.env c ω) b d (winnerPath Z ω b d n x hn hx) n := by
  have h := Seg.initial_path_dominated a p h0 Z ω b d
  have heq : layerValue Z (rectWeight ω) b d (Seg.len a) (Seg.endPos a)=layerValue Z (rectWeight ω) b d n x := by rw [ht,he]
  exact (h.trans_eq heq).trans_eq (winnerPath_value Z ω b d n x hn hx)

#print axioms Seg.initial_path_dominated
#print axioms winnerPath_optimal
end KpzJumpAudit.FiniteLPP
