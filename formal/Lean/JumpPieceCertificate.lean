import JumpIndexedCells

noncomputable section
open MeasureTheory Set LPP.Disjoint
namespace KpzJumpAudit.FiniteLPP

def Seg.pathMoving {N : ℕ} (a : Segment N)
    (p : Path (Seg.len a) ⟨Seg.disp a,by have := Seg.dispBound a;omega⟩)
    (v : ℝ) (i : ℕ) : ℝ :=
  (Seg.startPos a:ℝ)+(vertex p i).2.val-v*((Seg.startTime a:ℝ)+i)

theorem Seg.pathMoving_step {N : ℕ} (a : Segment N)
    (p : Path (Seg.len a) ⟨Seg.disp a,by have := Seg.dispBound a;omega⟩)
    (v : ℝ) (hv : 0≤v ∧ v≤1) (i : ℕ) (hi : i<Seg.len a) :
    |Seg.pathMoving a p v (i+1)-Seg.pathMoving a p v i|≤1 := by
  obtain ⟨h1,h2⟩ := vertex_step p i hi
  have h1' : ((vertex p i).2.val:ℝ)≤(vertex p (i+1)).2.val := by exact_mod_cast h1
  have h2' : ((vertex p (i+1)).2.val:ℝ)≤(vertex p i).2.val+1 := by exact_mod_cast h2
  unfold Seg.pathMoving
  push_cast
  rw [abs_le]
  constructor <;> nlinarith only [h1',h2',hv.1,hv.2]

theorem Seg.subSegment_moving {N : ℕ} (a : Segment N)
    (p : Path (Seg.len a) ⟨Seg.disp a,by have := Seg.dispBound a;omega⟩)
    (v : ℝ) (i j : ℕ) (hij : i≤j) (hj : j≤Seg.len a) :
    movingStart v (Seg.subSegment a p i j hij hj)=Seg.pathMoving a p v i ∧
      movingDisp v (Seg.subSegment a p i j hij hj)=Seg.pathMoving a p v j-Seg.pathMoving a p v i := by
  have h := vertex_displacement_bound p i j hij hj
  constructor
  · change ((Seg.startPos a+(vertex p i).2.val:ℕ):ℝ)-v*((Seg.startTime a+i:ℕ):ℝ)=_
    unfold Seg.pathMoving
    push_cast
    ring
  · change (((vertex p j).2.val-(vertex p i).2.val:ℕ):ℝ)-v*((j-i:ℕ):ℝ)=_
    rw [Nat.cast_sub h.1,Nat.cast_sub hij]
    unfold Seg.pathMoving
    ring

theorem Seg.path_score_step_le {N : ℕ} (a : Segment N)
    (p : Path (Seg.len a) ⟨Seg.disp a,by have := Seg.dispBound a;omega⟩)
    (ω : Site N → ℝᵒᵈ) (b d H : ℝ) (hω : ∀ v,OrderDual.ofDual (ω v)≤1)
    (hH : 1+|b|+|d|≤H) (i : ℕ) (hi : i<Seg.len a) :
    prefixScore (Seg.env a ω) b d p (i+1)-prefixScore (Seg.env a ω) b d p i≤H := by
  rw [prefix_succ_sub]
  obtain ⟨h1,h2⟩ := vertex_step p i hi
  have h1' : 0≤((vertex p (i+1)).2.val:ℝ)-(vertex p i).2.val := by
    exact sub_nonneg.mpr (by exact_mod_cast h1)
  have h2' : ((vertex p (i+1)).2.val:ℝ)-(vertex p i).2.val≤1 := by
    have h : ((vertex p (i+1)).2.val:ℝ)≤(vertex p i).2.val+1 := by exact_mod_cast h2
    linarith
  have hneg : -d * (((vertex p (i+1)).2.val:ℝ)-(vertex p i).2.val) ≤ |d| :=
    calc
      _ ≤ |d| * (((vertex p (i+1)).2.val:ℝ)-(vertex p i).2.val) :=
        mul_le_mul_of_nonneg_right (neg_le_abs d) h1'
      _ ≤ |d| * 1 := mul_le_mul_of_nonneg_left h2' (abs_nonneg d)
      _ = _ := mul_one _
  unfold stepScore Seg.env
  linarith only [hω (translateSite N (Seg.startTime a) (Seg.startPos a) (Seg.len a) (Seg.timeBound a) (Seg.spaceBound a) (vertex p (i+1))),neg_le_abs b,hneg,hH]

/-- Every successful completed greedy piece gives an actual cell test
certificate on arrivals of its subsegment. The original path is free
to depend on the full environment. -/
theorem piece_cell_certificate {N : ℕ} (T q : ℕ) (μ : Measure ℝᵒᵈ) (b d K η : ℝ)
    (a : Segment N) (p : Path (Seg.len a) ⟨Seg.disp a,by have := Seg.dispBound a;omega⟩)
    (ω : Site N → ℝᵒᵈ) (i j : ℕ) (hij : i≤j) (hj : j≤Seg.len a)
    (hT : Seg.endTime a≤T)
    (hpad : T≤Seg.startPos a+(vertex p i).2.val ∧ Seg.startPos a+(vertex p i).2.val+T≤N)
    (hqW : 0<q*timeWidth T μ b d K)
    (hvalid : let W := timeWidth T μ b d K
      let v := (preferredPos T μ b d:ℝ)/T
      cellValid N T q W (cellIndex (8*(q:ℝ)*W) (Seg.pathMoving a p v i)))
    (hcomp : let A := timeScale T μ b d
      let W := timeWidth T μ b d K
      let v := (preferredPos T μ b d:ℝ)/T
      CompletePiece (prefixScore (Seg.env a ω) b d p) (Seg.pathMoving a p v) (η*A) (8*(q:ℝ)*W) i j)
    (hsuccess : -(η*timeScale T μ b d)≤prefixScore (Seg.env a ω) b d p j-prefixScore (Seg.env a ω) b d p i) :
    let W := timeWidth T μ b d K
    let v := (preferredPos T μ b d:ℝ)/T
    let z := cellIndex (8*(q:ℝ)*W) (Seg.pathMoving a p v i)
    let a' := Seg.subSegment a p i j hij hj
    ∃ S : Finset (Site N), Witness (indexedCellEvent N T q μ b d K η z) ω S ∧
      ∀ w∈S,Seg.startTime a'<layer w ∧ layer w≤Seg.endTime a' := by
  dsimp only at hvalid hcomp ⊢
  let A := timeScale T μ b d
  let W := timeWidth T μ b d K
  let v := (preferredPos T μ b d:ℝ)/T
  let R := 8*(q:ℝ)*W
  let X := Seg.pathMoving a p v
  let z := cellIndex R (X i)
  let l := (cellOffset q W z).toNat
  let a' := Seg.subSegment a p i j hij hj
  have hvalid' : cellValid N T q W z := hvalid
  obtain ⟨hwin1,hwin2⟩ := cellIndex_mem_geometry q W hqW (X i) hvalid'.1
  obtain ⟨hmstart,hmdisp⟩ := Seg.subSegment_moving a p v i j hij hj
  have hgeom : cellGeometry N T l q μ b d K a' := by
    change Seg.endTime a'≤T ∧ T≤Seg.startPos a' ∧ Seg.startPos a'+T≤N ∧
      (l:ℝ)+2*W≤movingStart v a' ∧ movingStart v a'≤(l:ℝ)+2*W+R
    have hend : Seg.endTime a'=Seg.startTime a+j := by
      change Seg.startTime a+i+(j-i)=_
      omega
    rw [hend,hmstart]
    exact ⟨(Nat.add_le_add_left hj _).trans hT,hpad.1,hpad.2,hwin1,hwin2⟩
  have hs := CompletePiece.success hcomp hsuccess
  have hscore := Seg.subSegment_score_ge a p i j hij hj ω b d
  have hcell : η*A≤Seg.score a' ω b d ∨
      ((R≤movingDisp v a' ∨ movingDisp v a'≤ -R) ∧ -(η*A)≤Seg.score a' ω b d) := by
    rcases hs with hs | ⟨hs,hs'⟩
    · exact Or.inl (hs.trans hscore)
    · rw [hmdisp]
      exact Or.inr ⟨hs,hs'.trans hscore⟩
  obtain ⟨S,hS,harr⟩ := cellEvent_arrivals T l q μ b d K η ω a' hgeom hcell
  refine ⟨S,?_,harr⟩
  unfold indexedCellEvent
  dsimp only
  rw [if_pos hvalid']
  exact hS

#print axioms piece_cell_certificate
end KpzJumpAudit.FiniteLPP
