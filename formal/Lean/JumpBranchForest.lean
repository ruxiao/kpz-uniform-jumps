import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

noncomputable section
open Classical
namespace KpzJumpAudit

def branchNodes {α β : Type*} (S : Finset α) (T : Finset β) (f : α→β) : Finset β :=
  T.filter fun p=>2≤(S.filter fun x=>f x=p).card

/-- Every nonempty fiber contributes one child, and each branching
parent contributes at least one additional child. -/
theorem branches_plus_parents_le_children {α β : Type*} (S : Finset α) (T : Finset β)
    (f : α→β) (hf : ∀ x∈S,f x∈T) (hsurj : ∀ p∈T,∃ x∈S,f x=p) :
    T.card+(branchNodes S T f).card≤S.card := by
  classical
  have H (p : β) (hp:p∈T) : 1≤(S.filter fun x=>f x=p).card := by
    obtain ⟨x,hx,he⟩ := hsurj p hp
    exact Finset.card_pos.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,he⟩⟩
  calc
    T.card+(branchNodes S T f).card =
      ∑ p∈T,(1+(if 2≤(S.filter fun x=>f x=p).card then 1 else 0)) := by
        simp [branchNodes,Finset.sum_add_distrib]
    _≤∑ p∈T,(S.filter fun x=>f x=p).card := by
      apply Finset.sum_le_sum
      intro p hp
      have H₀ := H p hp
      split <;> omega
    _=S.card := (Finset.card_eq_sum_card_fiberwise hf).symm

/-- For a layered forest with no dead-end internal nodes, total
branching nodes plus roots cannot exceed the number of leaves. -/
theorem forest_branch_count {α : Type*} (levels : ℕ→Finset α) (parent : ℕ→α→α)
    (n : ℕ)
    (Hmap : ∀ t<n,∀ x∈levels (t+1),parent t x∈levels t)
    (Hsurj : ∀ t<n,∀ p∈levels t,∃ x∈levels (t+1),parent t x=p) :
    (levels 0).card+∑ t∈Finset.range n,(branchNodes (levels (t+1)) (levels t) (parent t)).card≤(levels n).card := by
  induction n with
  | zero=>simp
  | succ n ih=>
    rw [Finset.sum_range_succ]
    have H := ih (fun t ht=>Hmap t (by omega)) (fun t ht=>Hsurj t (by omega))
    have H' := branches_plus_parents_le_children (levels (n+1)) (levels n) (parent n)
      (Hmap n (by omega)) (Hsurj n (by omega))
    omega

#print axioms branches_plus_parents_le_children
#print axioms forest_branch_count
end KpzJumpAudit
