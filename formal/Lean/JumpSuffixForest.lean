import JumpBranchForest
import Mathlib.Data.List.Basic

noncomputable section
open Classical
namespace KpzJumpAudit

/-- Each restriction is stored backwards, beginning with the terminal.
A depth k node is its initial k+1 stations. -/
def suffixLevels (S : Finset (List ℤ)) (k : ℕ) : Finset (List ℤ) :=
  S.image fun P=>P.take (k+1)

def suffixParent (k : ℕ) (P : List ℤ) : List ℤ := P.take (k+1)

theorem suffixParent_maps (S : Finset (List ℤ)) (k : ℕ) :
    ∀ P∈suffixLevels S (k+1),suffixParent k P∈suffixLevels S k := by
  intro P hP
  obtain ⟨Q,hQ,rfl⟩ := Finset.mem_image.mp hP
  apply Finset.mem_image.mpr
  exact ⟨Q,hQ,by simp [suffixParent,List.take_take,Nat.min_eq_left (by omega : k+1≤k+1+1)]⟩

theorem suffixParent_surj (S : Finset (List ℤ)) (k : ℕ) :
    ∀ P∈suffixLevels S k,∃ Q∈suffixLevels S (k+1),suffixParent k Q=P := by
  intro P hP
  obtain ⟨Q,hQ,rfl⟩ := Finset.mem_image.mp hP
  refine ⟨Q.take (k+1+1),Finset.mem_image.mpr ⟨Q,hQ,rfl⟩,?_⟩
  simp [suffixParent,List.take_take,Nat.min_eq_left (by omega : k+1≤k+1+1)]

theorem suffixForest_bound (S : Finset (List ℤ)) (n : ℕ)
    (hlen : ∀ P∈S,P.length=n+1) :
    (suffixLevels S 0).card+
      ∑ k∈Finset.range n,(branchNodes (suffixLevels S (k+1)) (suffixLevels S k) (suffixParent k)).card≤S.card := by
  have H := forest_branch_count (suffixLevels S) suffixParent n
    (fun k _=>suffixParent_maps S k) (fun k _=>suffixParent_surj S k)
  have he : suffixLevels S n=S := by
    ext P
    constructor
    · intro hP
      obtain ⟨Q,hQ,h⟩ := Finset.mem_image.mp hP
      rw [←hlen Q hQ,List.take_length] at h
      simpa [←h] using hQ
    · intro hp
      exact Finset.mem_image.mpr ⟨P,hp,by rw [←hlen P hp,List.take_length]⟩
  rwa [he] at H

#print axioms suffixForest_bound
end KpzJumpAudit
