import JumpSuffixForest

noncomputable section
open Classical
namespace KpzJumpAudit

/-- Branching nodes are tagged by their depth, then projected to
the actual site: depth and last station in the reversed prefix. -/
def splitSites (S : Finset (List ℤ)) (n : ℕ) : Finset (ℕ×ℤ) :=
  (Finset.range n).biUnion fun k=>
    (branchNodes (suffixLevels S (k+1)) (suffixLevels S k) (suffixParent k)).image
      (fun P=>(k,P.getLastD 0))

theorem distinct_split_sites_bound (S : Finset (List ℤ)) (n : ℕ)
    (hlen : ∀ P∈S,P.length=n+1) :
    (suffixLevels S 0).card+(splitSites S n).card≤S.card := by
  have H := suffixForest_bound S n hlen
  have hsplit : (splitSites S n).card≤
      ∑ k∈Finset.range n,(branchNodes (suffixLevels S (k+1)) (suffixLevels S k) (suffixParent k)).card := by
    unfold splitSites
    exact Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun k _=>Finset.card_image_le))
  omega

/-- A shared backward prefix and two different next stations
witness a genuine branching node. Projection does not inflate count. -/
theorem shared_suffix_split_mem (S : Finset (List ℤ)) (n k : ℕ) (hk:k<n)
    (P Q : List ℤ) (hp:P∈S) (hq:Q∈S)
    (he : P.take (k+1)=Q.take (k+1))
    (hne : P.take (k+2)≠Q.take (k+2)) :
    (k,(P.take (k+1)).getLastD 0)∈splitSites S n := by
  classical
  let p := P.take (k+1)
  let u := P.take (k+2)
  let v := Q.take (k+2)
  have hp₀ : p∈suffixLevels S k := Finset.mem_image.mpr ⟨P,hp,rfl⟩
  have hu : u∈suffixLevels S (k+1) := Finset.mem_image.mpr ⟨P,hp,rfl⟩
  have hv : v∈suffixLevels S (k+1) := Finset.mem_image.mpr ⟨Q,hq,rfl⟩
  let F := (suffixLevels S (k+1)).filter fun x=>suffixParent k x=p
  have huF : u∈F := Finset.mem_filter.mpr ⟨hu,by simp [u,p,suffixParent,List.take_take]⟩
  have hvF : v∈F := Finset.mem_filter.mpr ⟨hv,by simp [v,p,suffixParent,List.take_take,he]⟩
  have hcard : 2≤F.card := by
    have he' : ({u,v}:Finset (List ℤ)).card=2 := by simp [show u≠v from hne]
    rw [←he']
    apply Finset.card_le_card
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl|hx
    · exact huF
    · have hh := Finset.mem_singleton.mp hx
      subst x;exact hvF
  have hb : p∈branchNodes (suffixLevels S (k+1)) (suffixLevels S k) (suffixParent k) :=
    by
      unfold branchNodes
      apply Finset.mem_filter.mpr
      refine ⟨hp₀,?_⟩
      convert hcard using 1
      congr 1
      ext Q
      simp [F]
  exact Finset.mem_biUnion.mpr ⟨k,Finset.mem_range.mpr hk,Finset.mem_image.mpr ⟨p,hb,rfl⟩⟩

#print axioms distinct_split_sites_bound
#print axioms shared_suffix_split_mem
end KpzJumpAudit
