import JumpAncestorHighStrip
import JumpAncestorBKR

noncomputable section
open Classical MeasureTheory Set
namespace KpzJumpAudit.FiniteLPP

/-- The actual restricted path score, not the optimizer on the slice,
is exactly the score increment of the full chosen path. -/
theorem Seg.actual_subSegment_score {N : ℕ} (a : Segment N)
    (p : Path (Seg.len a) ⟨Seg.disp a,by have := Seg.dispBound a;omega⟩)
    (i j : ℕ) (hij : i≤j) (hj : j≤Seg.len a) (ω : Site N→ℝᵒᵈ) (b d : ℝ) :
    prefixScore (Seg.env (Seg.subSegment a p i j hij hj) ω) b d (subPath p i j hij hj) (j-i)=
      prefixScore (Seg.env a ω) b d p j-prefixScore (Seg.env a ω) b d p i := by
  let a' := Seg.subSegment a p i j hij hj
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
  exact h

/-- A high-scoring full path necessarily has an actual high-scoring
slice. There is no change to a new maximizing witness, so distinct
predecessor chains remain disjoint on the selected time slice. -/
theorem Seg.exists_high_actual_slice {N : ℕ} (a : Segment N)
    (p : Path (Seg.len a) ⟨Seg.disp a,by have := Seg.dispBound a;omega⟩)
    (k : ℕ) (hk : 0<k) (t : ℕ→ℕ) (ht0 : t 0=0) (htk : t k=Seg.len a)
    (ht : Monotone t) (ω : Site N→ℝᵒᵈ) (b d : ℝ) (loss : ℕ→ℝ)
    (hscore : -(∑ j∈Finset.range k,loss j)≤prefixScore (Seg.env a ω) b d p (Seg.len a)) :
    ∃ j : Fin k, -loss j.val≤
      prefixScore (Seg.env (Seg.subSegment a p (t j.val) (t (j.val+1)) (ht (by omega)) (by
        rw [←htk]; exact ht j.isLt)) ω) b d
        (subPath p (t j.val) (t (j.val+1)) (ht (by omega)) (by
        rw [←htk]; exact ht j.isLt)) (t (j.val+1)-t j.val) := by
  by_contra! H
  let F := fun j=>prefixScore (Seg.env a ω) b d p (t j)
  have h0 : F 0=0 := by simp [F,ht0,prefix_zero]
  have hdi (j : ℕ) (hj : j<k) : F (j+1)-F j < -loss j := by
    have h := H ⟨j,hj⟩
    rw [Seg.actual_subSegment_score] at h
    exact h
  have hsum : ∀ j≤k, F j≤ -(∑ i∈Finset.range j,loss i) := by
    intro j hj
    induction j with
    | zero => simp [h0]
    | succ j ih =>
      rw [Finset.sum_range_succ]
      have h := hdi j (by omega)
      have h' := ih (by omega)
      linarith
  let j := k-1
  have hj : j<k := by unfold j;omega
  have hjk : j+1=k := by unfold j;omega
  have h' : F k< -(∑ i∈Finset.range k,loss i) := by
    have h := hdi j hj
    have hs := hsum j hj.le
    rw [←hjk,Finset.sum_range_succ]
    linarith
  change prefixScore (Seg.env a ω) b d p (t k)<_ at h'
  rw [htk] at h'
  linarith

/-- An actual slice reads a subset of its original path's arrivals.
Taking separately selected high slices never creates an overlap
between two previously disjoint full paths. -/
theorem Seg.subSegment_arrivals_subset {N : ℕ} (a : Segment N)
    (p : Path (Seg.len a) ⟨Seg.disp a,by have := Seg.dispBound a;omega⟩)
    (i j : ℕ) (hij : i≤j) (hj : j≤Seg.len a) :
    Seg.pathArrivalSites (Seg.subSegment a p i j hij hj) (subPath p i j hij hj) ⊆
      Seg.pathArrivalSites a p := by
  intro w hw
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hw
  obtain ⟨r,hr0,hrn,rfl⟩ := segment_visitor (subPath p i j hij hj) 0 (j-i) v hv
  have hrv := subPath_vertex p i j hij hj r hrn
  have hq : i+r≤Seg.len a := by omega
  unfold Seg.pathArrivalSites
  apply Finset.mem_image.mpr
  refine ⟨vertex p (i+r),?_,?_⟩
  · apply Finset.mem_image.mpr
    have hr : i+r-1+1=i+r := by omega
    exact ⟨i+r-1,Finset.mem_Ico.mpr ⟨Nat.zero_le _,by omega⟩,by rw [hr]⟩
  · have h1 := congrArg (fun z : Site (Seg.len a)=>z.1.val) hrv
    have h2 := congrArg (fun z : Site (Seg.len a)=>z.2.val) hrv
    change i+(vertex (subPath p i j hij hj) r).1.val=(vertex p (i+r)).1.val at h1
    change (vertex p i).2.val+(vertex (subPath p i j hij hj) r).2.val=(vertex p (i+r)).2.val at h2
    apply Prod.ext <;> apply Fin.ext
    · change Seg.startTime a+(vertex p (i+r)).1.val=
        Seg.startTime a+i+(vertex (subPath p i j hij hj) r).1.val
      omega
    · change Seg.startPos a+(vertex p (i+r)).2.val=
        Seg.startPos a+(vertex p i).2.val+(vertex (subPath p i j hij hj) r).2.val
      omega

#print axioms Seg.actual_subSegment_score
#print axioms Seg.exists_high_actual_slice
#print axioms Seg.subSegment_arrivals_subset
end KpzJumpAudit.FiniteLPP
