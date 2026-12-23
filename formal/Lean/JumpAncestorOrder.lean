import JumpPredecessorChains
import Mathlib.Algebra.Order.BigOperators.Group.Finset

noncomputable section
open Finset
namespace KpzJumpAudit

theorem layerParent_mono (Z : ℕ→ℝ) (ω : ℕ→ℕ→ℝ) (b d : ℝ) (t : ℕ) :
    Monotone (layerParent Z ω b d t) := by
  intro x y hxy
  rcases lt_or_eq_of_le hxy with hlt|rfl
  · have h1 := layerParent_step Z ω b d t x
    have h2 := layerParent_step Z ω b d t y
    omega
  · exact le_rfl

theorem backChain_mono (P : ℕ→ℕ→ℕ) (hP : ∀ t,Monotone (P t)) (n k : ℕ) :
    Monotone (fun x=>backChain P n x k) := by
  induction k with
  | zero => exact monotone_id
  | succ k ih =>
    intro x y hxy
    exact hP (n-(k+1)) (ih hxy)

theorem winningPosition_mono (P : ℕ→ℕ→ℕ) (hP : ∀ t,Monotone (P t)) (n t : ℕ) :
    Monotone (fun x=>winningPosition P n x t) :=
  backChain_mono P hP n (n-t)

theorem layerAncestor_mono (Z : ℕ→ℝ) (ω : ℕ→ℕ→ℝ) (b d : ℝ) (n : ℕ) :
    Monotone (fun x=>winningPosition (layerParent Z ω b d) n x 0) :=
  winningPosition_mono _ (layerParent_mono Z ω b d) _ _

/-- Number of distinct values of a nondecreasing map is exactly one
plus the number of adjacent changes. This is the deterministic
identity underlying E D_n(w)=1+w R_n. -/
theorem monotone_image_count (a : ℕ→ℕ) (ha : Monotone a) (j w : ℕ) :
    ((Finset.range (w+1)).image (fun k=>a (j+k))).card=
      1+∑ k∈Finset.range w,if a (j+k)≠a (j+k+1) then 1 else 0 := by
  induction w with
  | zero => simp
  | succ w ih =>
    have hR : Finset.range (w+1+1)=insert (w+1) (Finset.range (w+1)) := by
      ext k
      simp only [Finset.mem_range,Finset.mem_insert]
      omega
    rw [hR,Finset.image_insert,Finset.sum_range_succ]
    by_cases he : a (j+w)=a (j+w+1)
    · have hm : a (j+(w+1))∈(Finset.range (w+1)).image (fun k=>a (j+k)) := by
        apply Finset.mem_image.mpr
        refine ⟨w,Finset.mem_range.mpr (by omega),?_⟩
        simpa [Nat.add_assoc] using he
      rw [Finset.insert_eq_of_mem hm,if_neg (not_not.mpr he),ih]
      omega
    · have hm : a (j+(w+1))∉(Finset.range (w+1)).image (fun k=>a (j+k)) := by
        rintro h
        obtain ⟨k,hk,hek⟩ := Finset.mem_image.mp h
        have hk' : k≤w := by have := Finset.mem_range.mp hk;omega
        have H := ha (show j+k≤j+w by omega)
        have H' := ha (show j+w≤j+w+1 by omega)
        have he' : a (j+w)=a (j+w+1) := by
          have H'' : a (j+k)=a (j+w+1) := by simpa [Nat.add_assoc] using hek
          omega
        exact he he'
      rw [Finset.card_insert_of_notMem hm,if_pos he,ih]
      omega

#print axioms layerAncestor_mono
#print axioms monotone_image_count
end KpzJumpAudit
