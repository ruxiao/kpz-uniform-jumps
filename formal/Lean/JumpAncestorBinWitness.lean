import JumpAncestorTailUnion
import JumpAncestorActualSlice

noncomputable section
open Classical MeasureTheory Set
namespace KpzJumpAudit.FiniteLPP

/-- After choosing one actual high slice per distinct ancestor, a
large fiber supplies exactly floor(l/C) disjoint arrival witnesses
in a single strip/window bin. No new optimizing path is substituted. -/
theorem ancestor_bin_disjoint_witness {N : ℕ} {J B : Type*}
    [DecidableEq J] [DecidableEq B]
    (S : Finset J) (Bins : Finset B) (f : J→B) (hf : ∀ j∈S,f j∈Bins)
    (l C : ℕ) (hl : 0<l) (hC : 0<C) (hne : Bins.Nonempty)
    (hS : l^10≤S.card) (hB : Bins.card≤C*l^9)
    (a : J→Segment N)
    (p : ∀ j : J,Path (Seg.len (a j)) ⟨Seg.disp (a j),by have := Seg.dispBound (a j);omega⟩)
    (P : B→Segment N→Prop) (b d : ℝ) (H : B→ℝ) (ω : Site N→ℝᵒᵈ)
    (hP : ∀ j∈S,P (f j) (a j))
    (hs : ∀ j∈S,H (f j)≤prefixScore (Seg.env (a j) ω) b d (p j) (Seg.len (a j)))
    (hd : ∀ j∈S,∀ k∈S,j≠k→Disjoint (Seg.pathArrivalSites (a j) (p j)) (Seg.pathArrivalSites (a k) (p k))) :
    ω∈⋃ u∈Bins,disjointHighPaths (P u) b d (H u) (l/C) := by
  obtain ⟨u,hu,hlen⟩ := ancestor_bin_pigeonhole S Bins f hf l C hl hC hne hS hB
  let T := S.filter fun j=>f j=u
  let L := T.toList.take (l/C)
  let F := fun j : J=>Seg.pathArrivalSites (a j) (p j)
  have hmem (j : J) (hj : j∈L) : j∈S ∧ f j=u :=
    Finset.mem_filter.mp (Finset.mem_toList.mp (List.mem_of_mem_take hj))
  have hn : L.Nodup := T.nodup_toList.sublist (List.take_sublist _ _)
  have hd' : (L.map F).Pairwise Disjoint := by
    apply List.Pairwise.map _ _ (List.Pairwise.and_mem.1 hn)
    intro j k h
    exact hd j (hmem j h.1).1 k (hmem k h.2.1).1 h.2.2
  apply mem_iUnion.mpr
  refine ⟨u,mem_iUnion.mpr ⟨hu,?_⟩⟩
  refine ⟨L.map F,?_,hd',?_⟩
  · simp [L,T,hlen]
  · intro V hV
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hV
    obtain ⟨hSj,hfj⟩ := hmem j hj
    exact ⟨a j,by rw [←hfj];exact hP j hSj,p j,rfl,by rw [←hfj];exact hs j hSj⟩

#print axioms ancestor_bin_disjoint_witness
end KpzJumpAudit.FiniteLPP
