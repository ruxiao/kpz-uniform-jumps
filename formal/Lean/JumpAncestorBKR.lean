import JumpAncestorHighStrip
import JumpSegmentWitness
import JumpBadSegments

noncomputable section
open Classical MeasureTheory Set LPP.Disjoint
namespace KpzJumpAudit.FiniteLPP

/-- Certificate read directly from the chosen path; choosing a different
optimizing path could destroy the disjointness of ancestor witnesses. -/
def Seg.pathArrivalSites {N : ℕ} (a : Segment N)
    (p : Path (Seg.len a) ⟨Seg.disp a,by have := Seg.dispBound a;omega⟩) : Finset (Site N) :=
  (segmentSites p 0 (Seg.len a)).image (translateSite N (Seg.startTime a) (Seg.startPos a)
    (Seg.len a) (Seg.timeBound a) (Seg.spaceBound a))

theorem path_certifies_high_segment {N : ℕ} (P : Segment N → Prop) (b d H : ℝ)
    (x : Site N → ℝᵒᵈ) (a : Segment N) (ha : P a)
    (p : Path (Seg.len a) ⟨Seg.disp a,by have := Seg.dispBound a;omega⟩)
    (hs : H≤prefixScore (Seg.env a x) b d p (Seg.len a)) :
    x∈certified (segEvent N P b d H) (Seg.pathArrivalSites a p) := by
  intro y hy
  refine ⟨a,ha,?_⟩
  let n := Seg.len a
  have hscore : prefixScore (Seg.env a y) b d p n=prefixScore (Seg.env a x) b d p n := by
    rw [prefix_plane _ b d p n le_rfl,prefix_plane _ b d p n le_rfl]
    have hsum : (∑ j∈Finset.range n,OrderDual.ofDual (Seg.env a y (vertex p (j+1)))) =
        (∑ j∈Finset.range n,OrderDual.ofDual (Seg.env a x (vertex p (j+1)))) := by
      refine Finset.sum_congr rfl fun j hj=>?_
      have hv : translateSite N (Seg.startTime a) (Seg.startPos a) n (Seg.timeBound a) (Seg.spaceBound a) (vertex p (j+1)) ∈ Seg.pathArrivalSites a p := by
        apply Finset.mem_image.mpr
        refine ⟨_,?_,rfl⟩
        apply Finset.mem_image.mpr
        exact ⟨j,Finset.mem_Ico.mpr ⟨Nat.zero_le _,Finset.mem_range.mp hj⟩,rfl⟩
      change OrderDual.ofDual (y _) = OrderDual.ofDual (x _)
      rw [hy _ hv]
    rw [hsum]
  have hupper : prefixScore (Seg.env a y) b d p n≤Seg.score a y b d :=
    Finset.le_sup' (s:=Finset.univ) (fun p : Path n ⟨Seg.disp a,by have := Seg.dispBound a;omega⟩=>prefixScore (Seg.env a y) b d p n) (Finset.mem_univ p)
  exact (hs.trans_eq hscore.symm).trans hupper

/-- Exact disjoint-path probability for one fixed strip/bin. The
common-loss bound is the input, not derived by assuming independence. -/
theorem high_segments_disjoint_probability {N : ℕ} (μ : Measure ℝᵒᵈ)
    [IsProbabilityMeasure μ] (P : Segment N → Prop) (b d H δ : ℝ) (hδ : 0≤δ)
    (hprob : (Measure.infinitePi (fun _ : Site N => μ)).real (segEvent N P b d H)≤δ) (k : ℕ) :
    (Measure.infinitePi (fun _ : Site N => μ)).real
      {x | ∃ l : List (Finset (Site N)), l.length=k ∧ l.Pairwise Disjoint ∧
        ∀ S∈l, ∃ a : Segment N, P a ∧ ∃ p : Path (Seg.len a) ⟨Seg.disp a,by have := Seg.dispBound a;omega⟩,
          S=Seg.pathArrivalSites a p ∧ H≤prefixScore (Seg.env a x) b d p (Seg.len a)}≤δ^k := by
  let E := segEvent N P b d H
  let M := Measure.infinitePi (fun _ : Site N=>μ)
  have hb := lowerEvents_multiBox_le (fun _ : Site N=>μ) (L:=List.replicate k E)
    (fun A hA=>by have he := List.eq_of_mem_replicate hA;rw [he];exact segEvent_lower P b d H)
    (fun A hA=>by have he := List.eq_of_mem_replicate hA;rw [he];exact segEvent_measurable N P b d H)
  have hsub : {x | ∃ l : List (Finset (Site N)),l.length=k ∧ l.Pairwise Disjoint ∧
      ∀ S∈l,∃ a : Segment N,P a ∧ ∃ p : Path (Seg.len a) ⟨Seg.disp a,by have := Seg.dispBound a;omega⟩,
        S=Seg.pathArrivalSites a p ∧ H≤prefixScore (Seg.env a x) b d p (Seg.len a)} ⊆ multiBox (List.replicate k E) := by
    intro x hx
    obtain ⟨l,hl,hd,hw⟩ := hx
    rw [←hl]
    apply KpzJumpAudit.bands_certify_repeated l hd
    intro S hS
    obtain ⟨a,ha,p,rfl,hp⟩ := hw S hS
    exact path_certifies_high_segment P b d H x a ha p hp
  have h := (measureReal_mono (μ:=M) hsub).trans hb
  simp only [List.map_replicate,List.prod_replicate] at h
  exact h.trans (pow_le_pow_left₀ measureReal_nonneg hprob k)

#print axioms path_certifies_high_segment
#print axioms high_segments_disjoint_probability
end KpzJumpAudit.FiniteLPP
