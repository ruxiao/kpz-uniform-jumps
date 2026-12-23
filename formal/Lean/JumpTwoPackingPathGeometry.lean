import JumpTwoPackingRank
import Mathlib.Data.Int.Basic

noncomputable section
open Classical
namespace KpzJumpAudit

def firstLeft (p q : ℕ→ℤ) (a : ℕ) : Prop := ∀ t≤a,p t<q t
def slabDisjoint (p q : ℕ→ℤ) (a b : ℕ) : Prop := ∀ t,a≤t→t≤b→p t≠q t

/-- Two disjoint nearest-neighbor directed paths cannot change order
in a slab. The integer horizontal increment is either 0 or 1. -/
theorem first_disjoint_order (p q : ℕ→ℤ) (a : ℕ)
    (hp : ∀ t,p t≤p (t+1) ∧ p (t+1)≤p t+1)
    (hq : ∀ t,q t≤q (t+1) ∧ q (t+1)≤q t+1)
    (hd : slabDisjoint p q 0 a) :
    firstLeft p q a ∨ firstLeft q p a := by
  have h (p q : ℕ→ℤ) (hp : ∀ t,p t≤p (t+1) ∧ p (t+1)≤p t+1)
      (hq : ∀ t,q t≤q (t+1) ∧ q (t+1)≤q t+1)
      (hneq : ∀ t≤a,p t≠q t) (h₀:p 0<q 0) :
      firstLeft p q a := by
    intro t ht
    induction t with
    | zero=>exact h₀
    | succ t ih=>
      have H := ih (by omega)
      have Hneq := hneq (t+1) ht
      have hp' := (hp t).2
      have hq' := (hq t).1
      omega
  rcases lt_or_gt_of_ne (hd 0 le_rfl (Nat.zero_le _)) with h₀|h₀
  · exact Or.inl (h p q hp hq (fun t ht=>hd t (Nat.zero_le _) ht) h₀)
  · exact Or.inr (h q p hq hp (fun t ht=>(hd t (Nat.zero_le _) ht).symm) h₀)

/-- Lemma 3.1 first assertion, for any finite collection of distinct
middle restrictions with the actual two-meeting uniqueness property.
The latter follows from unique finite geodesics; stated explicitly
here so that no planarity or probabilistic assumption is hidden. -/
theorem two_packing_middle_restrictions (S : Finset (ℕ→ℤ)) (a b n M₁ M₂ : ℕ)
    (hab:a≤b) (hbn:b≤n)
    (hstep : ∀ p∈S,∀ t,p t≤p (t+1) ∧ p (t+1)≤p t+1)
    (hunique : ∀ p∈S,∀ q∈S,∀ t u,t≤a→b≤u→u≤n→p t=q t→p u=q u→
      ∀ v,a≤v→v≤b→p v=q v)
    (hdistinct : ∀ p∈S,∀ q∈S,(∀ v,a≤v→v≤b→p v=q v)→p=q)
    (hfirst : ∀ L : List (ℕ→ℤ),L.Pairwise (fun p q=>firstLeft p q a)→(∀ p∈L,p∈S)→L.length≤M₁)
    (hsecond : ∀ F : Finset (ℕ→ℤ),F⊆S→
      (∀ p∈F,∀ q∈F,p≠q→slabDisjoint p q b n)→F.card≤M₂) :
    S.card≤M₁*M₂ := by
  apply two_packing_rank_bound S (fun p q=>firstLeft p q a) (fun p q=>slabDisjoint p q b n) M₁ M₂
  · intro x y z hxy hyz t ht
    exact (hxy t ht).trans (hyz t ht)
  · exact hfirst
  · exact hsecond
  · intro p hp q hq hne hnp hnq
    have hmeet : ∃ t≤a,p t=q t := by
      by_contra! hh
      exact (first_disjoint_order p q a (hstep p hp) (hstep q hq)
        (fun t _ ht=>hh t ht)).elim hnp hnq
    obtain ⟨t,ht,he⟩ := hmeet
    intro u hu hun hEq
    exact hne (hdistinct p hp q hq (hunique p hp q hq t u ht hu hun he hEq))

#print axioms first_disjoint_order
#print axioms two_packing_middle_restrictions
end KpzJumpAudit
