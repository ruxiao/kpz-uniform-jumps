import JumpAncestorTailUnion

noncomputable section
open Classical MeasureTheory Set
namespace KpzJumpAudit.FiniteLPP

theorem pathScore_measurable {N : ℕ} (a : Segment N)
    (p : Path (Seg.len a) ⟨Seg.disp a,by have := Seg.dispBound a;omega⟩) (b d : ℝ) :
    Measurable (fun x=>prefixScore (Seg.env a x) b d p (Seg.len a)) :=
  (measurable_prefixScore p b d (Seg.len a)).comp
    (Measurable.of_eval fun _=>measurable_pi_apply _)

theorem highArrival_measurable {N : ℕ} (P : Segment N→Prop) (b d H : ℝ)
    (S : Finset (Site N)) :
    MeasurableSet {x | ∃ a : Segment N,P a ∧
      ∃ p : Path (Seg.len a) ⟨Seg.disp a,by have := Seg.dispBound a;omega⟩,
      S=Seg.pathArrivalSites a p ∧ H≤prefixScore (Seg.env a x) b d p (Seg.len a)} := by
  let E (a : Segment N) (p : Path (Seg.len a) ⟨Seg.disp a,by have := Seg.dispBound a;omega⟩) :=
    {x | H≤prefixScore (Seg.env a x) b d p (Seg.len a)}
  have he : {x | ∃ a : Segment N,P a ∧
      ∃ p : Path (Seg.len a) ⟨Seg.disp a,by have := Seg.dispBound a;omega⟩,
      S=Seg.pathArrivalSites a p ∧ H≤prefixScore (Seg.env a x) b d p (Seg.len a)} =
      ⋃ a : Segment N, ⋃ p : Path (Seg.len a) ⟨Seg.disp a,by have := Seg.dispBound a;omega⟩,
        if P a ∧ S=Seg.pathArrivalSites a p then E a p else ∅ := by
    ext x
    simp only [mem_setOf_eq,mem_iUnion]
    constructor
    · rintro ⟨a,ha,p,hp,hH⟩
      exact ⟨a,p,by simpa [ha,hp,E] using hH⟩
    · rintro ⟨a,p,h⟩
      split at h
      · rename_i hc
        exact ⟨a,hc.1,p,hc.2,h⟩
      · exact (Set.notMem_empty _ h).elim
  rw [he]
  apply MeasurableSet.iUnion
  intro a
  apply MeasurableSet.iUnion
  intro p
  split
  · exact measurableSet_le measurable_const (pathScore_measurable a p b d)
  · exact MeasurableSet.empty

/-- The actual disjoint high path event is measurable, not merely
a subset of the BKR box event. Certificates are finite paths. -/
theorem disjointHighPaths_measurable {N : ℕ} (P : Segment N→Prop) (b d H : ℝ) (k : ℕ) :
    MeasurableSet (disjointHighPaths P b d H k) := by
  let E (S : Finset (Site N)) := {x | ∃ a : Segment N,P a ∧
      ∃ p : Path (Seg.len a) ⟨Seg.disp a,by have := Seg.dispBound a;omega⟩,
      S=Seg.pathArrivalSites a p ∧ H≤prefixScore (Seg.env a x) b d p (Seg.len a)}
  have he : disjointHighPaths P b d H k =
      ⋃ l : List (Finset (Site N)), if l.length=k ∧ l.Pairwise Disjoint then ⋂ S∈l.toFinset,E S else ∅ := by
    ext x
    simp only [disjointHighPaths,mem_setOf_eq,mem_iUnion]
    constructor
    · rintro ⟨l,hl,hd,h⟩
      refine ⟨l,?_⟩
      rw [if_pos ⟨hl,hd⟩]
      exact mem_iInter.mpr fun S=>mem_iInter.mpr fun hS=>h S (List.mem_toFinset.mp hS)
    · rintro ⟨l,h⟩
      split at h
      · rename_i hc
        exact ⟨l,hc.1,hc.2,fun S hS=>mem_iInter.mp (mem_iInter.mp h S) (List.mem_toFinset.mpr hS)⟩
      · exact (Set.notMem_empty _ h).elim
  rw [he]
  apply MeasurableSet.iUnion
  intro l
  split
  · exact MeasurableSet.iInter fun S=>MeasurableSet.iInter fun _=>highArrival_measurable P b d H S
  · exact MeasurableSet.empty

#print axioms disjointHighPaths_measurable
end KpzJumpAudit.FiniteLPP
