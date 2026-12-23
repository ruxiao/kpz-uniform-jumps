import JumpPredecessorValue
import JumpSegment

noncomputable section
open Classical MeasureTheory Set
namespace KpzJumpAudit.FiniteLPP

def rectWeight {N : ℕ} (ω : Site N→ℝᵒᵈ) (t x : ℕ) : ℝ :=
  OrderDual.ofDual (ω (time N t,time N x))

def winnerParent {N : ℕ} (Z : ℕ→ℝ) (ω : Site N→ℝᵒᵈ) (b d : ℝ) : ℕ→ℕ→ℕ :=
  layerParent Z (rectWeight ω) b d

def winnerOrigin {N : ℕ} (Z : ℕ→ℝ) (ω : Site N→ℝᵒᵈ) (b d : ℝ) (n x : ℕ) : ℕ :=
  winningPosition (winnerParent Z ω b d) n x 0

theorem winnerOrigin_bounds {N : ℕ} (Z : ℕ→ℝ) (ω : Site N→ℝᵒᵈ) (b d : ℝ) (n x : ℕ) :
    winnerOrigin Z ω b d n x≤x ∧ x≤winnerOrigin Z ω b d n x+n := by
  have h := winningPosition_interval Z (rectWeight ω) b d n x n le_rfl
  dsimp only at h
  rw [winningPosition_end] at h
  exact ⟨h.1,h.2.1⟩

def winnerSegment {N : ℕ} (Z : ℕ→ℝ) (ω : Site N→ℝᵒᵈ) (b d : ℝ) (n x : ℕ)
    (hn : n≤N) (hx : x+n≤N) : Segment N :=
  Seg.make N 0 (winnerOrigin Z ω b d n x) n (x-winnerOrigin Z ω b d n x)
    (by omega) (by have := (winnerOrigin_bounds Z ω b d n x).1;omega)
    (by have := (winnerOrigin_bounds Z ω b d n x).2;omega)

/-- Convert the common dynamic predecessor chain to an actual finite
up-right path. Its starting position is the ancestor, its terminal x. -/
def winnerPath {N : ℕ} (Z : ℕ→ℝ) (ω : Site N→ℝᵒᵈ) (b d : ℝ) (n x : ℕ)
    (hn : n≤N) (hx : x+n≤N) :
    let a := winnerSegment Z ω b d n x hn hx
    Path (Seg.len a) ⟨Seg.disp a,by have := Seg.dispBound a;omega⟩ := by
  dsimp only
  let P := winnerParent Z ω b d
  let f (t : Fin (n+1)) : Fin (n+1) :=
    ⟨winningPosition P n x t.val-winnerOrigin Z ω b d n x,by
      have H := winningPosition_interval Z (rectWeight ω) b d n x t.val (Nat.le_of_lt_succ t.isLt)
      change winningPosition P n x 0≤winningPosition P n x t.val ∧
        winningPosition P n x t.val≤winningPosition P n x 0+t.val ∧ _ at H
      change winningPosition P n x t.val-winningPosition P n x 0<n+1
      omega⟩
  refine ⟨f,?_⟩
  refine ⟨?_,?_,?_⟩
  · apply Fin.ext
    change winningPosition P n x 0-winningPosition P n x 0=0
    omega
  · apply Fin.ext
    change winningPosition P n x n-winnerOrigin Z ω b d n x=x-winnerOrigin Z ω b d n x
    rw [winningPosition_end]
  · intro t
    have hs := winningPosition_step Z (rectWeight ω) b d n x t.val t.isLt
    change winningPosition P n x t.val≤winningPosition P n x (t.val+1) ∧
      winningPosition P n x (t.val+1)≤winningPosition P n x t.val+1 at hs
    change winningPosition P n x t.val-winnerOrigin Z ω b d n x≤
        winningPosition P n x (t.val+1)-winnerOrigin Z ω b d n x ∧
      winningPosition P n x (t.val+1)-winnerOrigin Z ω b d n x≤
        winningPosition P n x t.val-winnerOrigin Z ω b d n x+1
    omega

theorem winnerPath_position {N : ℕ} (Z : ℕ→ℝ) (ω : Site N→ℝᵒᵈ) (b d : ℝ) (n x : ℕ)
    (hn : n≤N) (hx : x+n≤N) (t : ℕ) (ht : t≤n) :
    Seg.startPos (winnerSegment Z ω b d n x hn hx)+(vertex (winnerPath Z ω b d n x hn hx) t).2.val=
      winningPosition (winnerParent Z ω b d) n x t := by
  let P := winnerParent Z ω b d
  have H := (winningPosition_interval Z (rectWeight ω) b d n x t ht).1
  change winningPosition P n x 0≤winningPosition P n x t at H
  change winningPosition P n x 0+(winningPosition P n x (min t n)-winningPosition P n x 0)=winningPosition P n x t
  rw [min_eq_left ht]
  omega

theorem winnerPath_value {N : ℕ} (Z : ℕ→ℝ) (ω : Site N→ℝᵒᵈ) (b d : ℝ) (n x : ℕ)
    (hn : n≤N) (hx : x+n≤N) :
    let a := winnerSegment Z ω b d n x hn hx
    layerValue Z (rectWeight ω) b d n x =
      Z (Seg.startPos a)+prefixScore (Seg.env a ω) b d (winnerPath Z ω b d n x hn hx) n := by
  dsimp only
  let P := winnerParent Z ω b d
  let a := winnerSegment Z ω b d n x hn hx
  let p := winnerPath Z ω b d n x hn hx
  have h := winningPosition_value Z (rectWeight ω) b d n x n le_rfl
  dsimp only at h
  rw [winningPosition_end] at h
  change _=Z (Seg.startPos a)+prefixScore (Seg.env a ω) b d p n
  rw [h,prefixScore]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_range.mp hj
  have hp0 := winnerPath_position Z ω b d n x hn hx j hj'.le
  have hp1 := winnerPath_position Z ω b d n x hn hx (j+1) (by omega)
  have H := winningPosition_interval Z (rectWeight ω) b d n x (j+1) (by omega)
  have hpos : winningPosition P n x (j+1)≤N := by
    have hh : winningPosition P n x (j+1)≤x := H.2.2
    omega
  have ht : j+1≤N := by omega
  have he : rectWeight ω (j+1) (winningPosition P n x (j+1))=
      OrderDual.ofDual (Seg.env a ω (vertex p (j+1))) := by
    unfold rectWeight Seg.env
    congr 1
    congr 1
    apply Prod.ext <;> apply Fin.ext
    · change min (j+1) N=0+min (j+1) n
      rw [min_eq_left ht,min_eq_left (by omega : j+1≤n)]
      omega
    · change min (winningPosition P n x (j+1)) N=Seg.startPos a+(vertex p (j+1)).2.val
      rw [min_eq_left hpos]
      exact hp1.symm
  change rectWeight ω (j+1) (winningPosition P n x (j+1))-b-
      d*((winningPosition P n x (j+1):ℝ)-winningPosition P n x j)=stepScore (Seg.env a ω) b d p j
  unfold stepScore
  rw [he]
  have h0 : (Seg.startPos a:ℝ)+(vertex p j).2.val=winningPosition P n x j := by exact_mod_cast hp0
  have h1 : (Seg.startPos a:ℝ)+(vertex p (j+1)).2.val=winningPosition P n x (j+1) := by exact_mod_cast hp1
  have hh : (winningPosition P n x (j+1):ℝ)-winningPosition P n x j=
      ((vertex p (j+1)).2.val:ℝ)-(vertex p j).2.val := by linarith only [h0,h1]
  rw [hh]

#print axioms winnerPath_position
#print axioms winnerPath_value
end KpzJumpAudit.FiniteLPP
