import JumpSmallCell

noncomputable section
open MeasureTheory Set
namespace KpzJumpAudit.FiniteLPP

theorem vertex_displacement_bound {n : ℕ} {y : Fin (n+1)} (p : Path n y)
    (i j : ℕ) (hij : i≤j) (hj : j≤n) :
    (vertex p i).2.val≤(vertex p j).2.val ∧
      (vertex p j).2.val≤(vertex p i).2.val+(j-i) := by
  induction j generalizing i with
  | zero =>
    have he : i=0 := Nat.eq_zero_of_le_zero hij
    subst i
    simp
  | succ j ih =>
    rcases lt_or_eq_of_le hij with h | rfl
    · have h1 := ih i (by omega) (by omega)
      have h2 := vertex_step p j (by omega)
      omega
    · simp

def subPathFun {n : ℕ} {y : Fin (n+1)} (p : Path n y) (i j : ℕ) (hij : i≤j) (hj : j≤n)
    (t : Fin (j-i+1)) : Fin (j-i+1) :=
  ⟨(vertex p (i+t.val)).2.val-(vertex p i).2.val,by
    have h := vertex_displacement_bound p i (i+t.val) (by omega) (by omega)
    omega⟩

def subPath {n : ℕ} {y : Fin (n+1)} (p : Path n y) (i j : ℕ) (hij : i≤j) (hj : j≤n) :
    Path (j-i) ⟨(vertex p j).2.val-(vertex p i).2.val,by have := vertex_displacement_bound p i j hij hj;omega⟩ := by
  let f := subPathFun p i j hij hj
  refine ⟨f,?_,?_,?_⟩
  · apply Fin.ext; simp [f,subPathFun]
  · apply Fin.ext
    change (vertex p (i+(j-i))).2.val-(vertex p i).2.val=(vertex p j).2.val-(vertex p i).2.val
    rw [Nat.add_sub_of_le hij]
  · intro t
    have h := vertex_step p (i+t.val) (by omega)
    have h0 := vertex_displacement_bound p i (i+t.val) (by omega) (by omega)
    change (vertex p (i+t.val)).2.val-(vertex p i).2.val≤(vertex p (i+(t.val+1))).2.val-(vertex p i).2.val ∧
      (vertex p (i+(t.val+1))).2.val-(vertex p i).2.val≤(vertex p (i+t.val)).2.val-(vertex p i).2.val+1
    rw [← Nat.add_assoc]
    omega

theorem subPath_vertex {n : ℕ} {y : Fin (n+1)} (p : Path n y) (i j : ℕ) (hij : i≤j) (hj : j≤n)
    (t : ℕ) (ht : t≤j-i) :
    translateSite n i (vertex p i).2.val (j-i) (by omega)
      (by have := vertex_x_le_time p i (by omega);omega) (vertex (subPath p i j hij hj) t) = vertex p (i+t) := by
  apply Prod.ext <;> apply Fin.ext
  · change i+(time (j-i) t).val=(time n (i+t)).val
    rw [time_val ht,time_val (by omega)]
  · have h := vertex_displacement_bound p i (i+t) (by omega) (by omega)
    change (vertex p i).2.val+((vertex p (i+(time (j-i) t).val)).2.val-(vertex p i).2.val)=(vertex p (i+t)).2.val
    rw [time_val ht,Nat.add_sub_of_le h.1]

/-- Restriction of an actual path to a time interval. No new optimizer or
independence is invoked. -/
theorem subPath_score {n : ℕ} {y : Fin (n+1)} (p : Path n y) (i j : ℕ) (hij : i≤j) (hj : j≤n)
    (ω : Site n → ℝᵒᵈ) (b d : ℝ) :
    prefixScore (fun v => ω (translateSite n i (vertex p i).2.val (j-i) (by omega)
      (by have := vertex_x_le_time p i (by omega);omega) v)) b d (subPath p i j hij hj) (j-i) =
      prefixScore ω b d p j-prefixScore ω b d p i := by
  rw [prefix_segment ω b d p i j hij]
  unfold prefixScore
  have hstep (t : ℕ) (ht : t<j-i) :
      stepScore (fun v => ω (translateSite n i (vertex p i).2.val (j-i) (by omega)
      (by have := vertex_x_le_time p i (by omega);omega) v)) b d (subPath p i j hij hj) t =
      stepScore ω b d p (i+t) := by
    have h0 := congrArg (fun v : Site n => v.2.val) (subPath_vertex p i j hij hj t ht.le)
    have h1 := congrArg (fun v : Site n => v.2.val) (subPath_vertex p i j hij hj (t+1) (by omega))
    change (vertex p i).2.val+(vertex (subPath p i j hij hj) t).2.val=(vertex p (i+t)).2.val at h0
    change (vertex p i).2.val+(vertex (subPath p i j hij hj) (t+1)).2.val=(vertex p (i+(t+1))).2.val at h1
    have hc0 : ((vertex p i).2.val:ℝ)+(vertex (subPath p i j hij hj) t).2.val=(vertex p (i+t)).2.val := by exact_mod_cast h0
    have hc1 : ((vertex p i).2.val:ℝ)+(vertex (subPath p i j hij hj) (t+1)).2.val=(vertex p (i+(t+1))).2.val := by exact_mod_cast h1
    unfold stepScore
    dsimp only
    rw [subPath_vertex p i j hij hj (t+1) (by omega)]
    rw [← Nat.add_assoc] at hc1 ⊢
    have hd : ((vertex (subPath p i j hij hj) (t+1)).2.val:ℝ)-(vertex (subPath p i j hij hj) t).2.val =
        ((vertex p (i+t+1)).2.val:ℝ)-(vertex p (i+t)).2.val := by linarith only [hc0,hc1]
    rw [hd]
  calc
    _ = ∑ t ∈ Finset.range (j-i),stepScore ω b d p (i+t) :=
      Finset.sum_congr rfl fun t ht => hstep t (Finset.mem_range.mp ht)
    _ = _ := by
      rw [← Finset.sum_Ico_eq_sum_range]

def Seg.subSegment {N : ℕ} (a : Segment N) (p : Path (Seg.len a)
    ⟨Seg.disp a,by have := Seg.dispBound a;omega⟩) (i j : ℕ) (hij : i≤j) (hj : j≤Seg.len a) : Segment N :=
  Seg.make N (Seg.startTime a+i) (Seg.startPos a+(vertex p i).2.val) (j-i)
    ((vertex p j).2.val-(vertex p i).2.val)
    (by have := Seg.timeBound a;omega)
    (by have := Seg.spaceBound a;have := vertex_x_le_time p i (by omega);omega)
    (by have := vertex_displacement_bound p i j hij hj;omega)

theorem Seg.subSegment_score_ge {N : ℕ} (a : Segment N) (p : Path (Seg.len a)
    ⟨Seg.disp a,by have := Seg.dispBound a;omega⟩) (i j : ℕ) (hij : i≤j) (hj : j≤Seg.len a)
    (ω : Site N → ℝᵒᵈ) (b d : ℝ) :
    prefixScore (Seg.env a ω) b d p j-prefixScore (Seg.env a ω) b d p i ≤
      Seg.score (Seg.subSegment a p i j hij hj) ω b d := by
  let a' := Seg.subSegment a p i j hij hj
  let q := subPath p i j hij hj
  have h := subPath_score p i j hij hj (Seg.env a ω) b d
  have he : (fun v : Site (j-i) => Seg.env a ω (translateSite (Seg.len a) i (vertex p i).2.val
      (j-i) (by omega) (by have := vertex_x_le_time p i (by omega);omega) v))=Seg.env a' ω := by
    funext v
    change ω (translateSite N (Seg.startTime a) (Seg.startPos a) (Seg.len a) _ _
      (translateSite (Seg.len a) i (vertex p i).2.val (j-i) _ _ v)) =
      ω (translateSite N (Seg.startTime a+i) (Seg.startPos a+(vertex p i).2.val) (j-i) _ _ v)
    congr 1
    apply Prod.ext <;> apply Fin.ext <;> simp [translateSite,Nat.add_assoc]
  rw [he] at h
  have hu : prefixScore (Seg.env a' ω) b d q (j-i)≤Seg.score a' ω b d :=
    Finset.le_sup' (s := Finset.univ) (fun p => prefixScore (Seg.env a' ω) b d p (j-i)) (Finset.mem_univ q)
  change _ ≤ Seg.score a' ω b d
  rw [← h]
  exact hu

#print axioms subPath_score
#print axioms Seg.subSegment_score_ge
end KpzJumpAudit.FiniteLPP
