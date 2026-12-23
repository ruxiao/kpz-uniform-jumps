import JumpDisjointFamilyGoodBins

noncomputable section
open Classical
namespace KpzJumpAudit.FiniteLPP

/-- Pairwise disjoint restrictions use distinct first arrivals.
Counting the possible first arrivals gives the exact corridor cap,
even for an arbitrarily selected finite family. -/
theorem disjoint_corridor_card {N : ℕ} {J : Type*} (S : Finset J)
    (n u i L W : ℕ) (hn : 0<n) (hi : L*W ≤ i) (v : ℝ) (hv : 0 ≤ v  ∧  v ≤ 1)
    (a : J → Segment N)
    (p : ∀ j : J,Path (Seg.len (a j)) ⟨Seg.disp (a j),by have := Seg.dispBound (a j);omega⟩)
    (hlen : ∀ j,Seg.len (a j)=n) (htime : ∀ j,Seg.startTime (a j)=u)
    (hcorr : ∀ j∈S,
      let x := Seg.startPos (a j)+(vertex (p j) 1).2.val
      (i:ℝ)-L*W ≤ (x:ℝ)-v*(u+1)  ∧  (x:ℝ)-v*(u+1) ≤ (i:ℝ)+((L:ℝ)+1)*W)
    (hdisj : ∀ j∈S,∀ k∈S,j ≠ k → Disjoint (Seg.pathArrivalSites (a j) (p j)) (Seg.pathArrivalSites (a k) (p k))) :
    S.card ≤ (2*L+1)*W+2 := by
  let c := lossAnchor i W L v (u+1)
  let z := (2*L+1)*W+2
  let f (j : J) := Seg.startPos (a j)+(vertex (p j) 1).2.val
  let F := Finset.Ico c (c+z)
  have hmap : ∀ j∈S,f j∈F := by
    intro j hj
    apply Finset.mem_Ico.mpr
    apply loss_anchor_covers i W L z (u+1) v hv hi le_rfl (f j)
    push_cast
    exact hcorr j hj
  let site (j : J) := translateSite N (Seg.startTime (a j)) (Seg.startPos (a j))
    (Seg.len (a j)) (Seg.timeBound (a j)) (Seg.spaceBound (a j)) (vertex (p j) 1)
  have hmem (j : J) : site j∈Seg.pathArrivalSites (a j) (p j) := by
    unfold Seg.pathArrivalSites site
    apply Finset.mem_image.mpr
    refine ⟨vertex (p j) 1,?_,rfl⟩
    apply Finset.mem_image.mpr
    exact ⟨0,Finset.mem_Ico.mpr ⟨le_rfl,by rw [hlen];omega⟩,by simp⟩
  have hinj : ∀ j∈S,∀ k∈S,f j=f k → j=k := by
    intro j hj k hk he
    by_contra H
    have hsite : site j=site k := by
      apply Prod.ext <;> apply Fin.ext
      · change Seg.startTime (a j)+(vertex (p j) 1).1.val=Seg.startTime (a k)+(vertex (p k) 1).1.val
        have hjt : (vertex (p j) 1).1.val=1 := layer_vertex (p j) 1 (by rw [hlen];omega)
        have hkt : (vertex (p k) 1).1.val=1 := layer_vertex (p k) 1 (by rw [hlen];omega)
        rw [htime,htime,hjt,hkt]
      · exact he
    exact (Finset.disjoint_left.mp (hdisj j hj k hk H)) (hmem j) (hsite.symm ▸ hmem k)
  have H := Finset.card_le_card_of_injOn f hmap hinj
  simpa [F,Nat.card_Ico,z] using H

#print axioms disjoint_corridor_card
end KpzJumpAudit.FiniteLPP
