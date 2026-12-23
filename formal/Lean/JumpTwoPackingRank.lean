import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.Pairwise
import Mathlib.Tactic

noncomputable section
open Classical Set
namespace KpzJumpAudit

/-- Finite first-packing height: longest strict chain beginning at x.
We count the tail length so its range lies in {0,...,M₁−1}. -/
def chainTailLengths {α : Type*} (S : Finset α) (R : α→α→Prop) (x : α) : Set ℕ :=
  {n | ∃ L : List α, L.length=n ∧ (x::L).Pairwise R ∧ ∀ y∈x::L,y∈S}

theorem chainTail_nonempty {α : Type*} (S : Finset α) (R : α→α→Prop) (x : α)
    (hx:x∈S) : (chainTailLengths S R x).Nonempty := by
  exact ⟨0,[],rfl,by simp,by simpa using hx⟩

theorem chainTail_bdd {α : Type*} (S : Finset α) (R : α→α→Prop) (M : ℕ)
    (hM : ∀ L : List α,L.Pairwise R→(∀ x∈L,x∈S)→L.length≤M) (x : α) :
    BddAbove (chainTailLengths S R x) := by
  refine ⟨M,?_⟩
  rintro n ⟨L,hL,hP,hS⟩
  have H := hM (x::L) hP hS
  simp only [List.length_cons,hL] at H
  omega

def chainRank {α : Type*} (S : Finset α) (R : α→α→Prop) (x : α) : ℕ :=
  sSup (chainTailLengths S R x)

theorem chainRank_lt_bound {α : Type*} (S : Finset α) (R : α→α→Prop) (M : ℕ)
    (hM : ∀ L : List α,L.Pairwise R→(∀ x∈L,x∈S)→L.length≤M) (x : α) (hx:x∈S) :
    chainRank S R x<M := by
  obtain ⟨L,hL,hP,hS⟩ := Nat.sSup_mem (chainTail_nonempty S R x hx) (chainTail_bdd S R M hM x)
  have H := hM (x::L) hP hS
  change L.length=chainRank S R x at hL
  simp only [List.length_cons,hL] at H
  omega

theorem chainRank_strict {α : Type*} (S : Finset α) (R : α→α→Prop) (M : ℕ)
    (htrans : ∀ {x y z},R x y→R y z→R x z)
    (hM : ∀ L : List α,L.Pairwise R→(∀ x∈L,x∈S)→L.length≤M)
    (x y : α) (hx:x∈S) (hy:y∈S) (hxy:R x y) :
    chainRank S R y<chainRank S R x := by
  obtain ⟨L,hL,hP,hS⟩ := Nat.sSup_mem (chainTail_nonempty S R y hy) (chainTail_bdd S R M hM y)
  change L.length=chainRank S R y at hL
  have hPL : (x::y::L).Pairwise R := List.pairwise_cons.mpr ⟨
    (fun z hz=>by
      rcases List.mem_cons.mp hz with rfl|hz
      · exact hxy
      · exact htrans hxy ((List.pairwise_cons.mp hP).1 _ hz)),hP⟩
  have hSL : ∀ z∈x::y::L,z∈S := by
    intro z hz
    rcases List.mem_cons.mp hz with rfl|hz
    · exact hx
    · exact hS z hz
  have he : chainRank S R y+1∈chainTailLengths S R x :=
    ⟨y::L,by simp [hL],hPL,hSL⟩
  exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_csSup (chainTail_bdd S R M hM x) he)

/-- The exact finite two-packing rank bound. Equal-rank pairs cannot
be ordered by R and therefore form a second packing for Q. -/
theorem two_packing_rank_bound {α : Type*} (S : Finset α) (R Q : α→α→Prop)
    (M₁ M₂ : ℕ)
    (htrans : ∀ {x y z},R x y→R y z→R x z)
    (hfirst : ∀ L : List α,L.Pairwise R→(∀ x∈L,x∈S)→L.length≤M₁)
    (hsecond : ∀ F : Finset α,F⊆S→
      (∀ x∈F,∀ y∈F,x≠y→Q x y)→F.card≤M₂)
    (hbridge : ∀ x∈S,∀ y∈S,x≠y→¬R x y→¬R y x→Q x y) :
    S.card≤M₁*M₂ := by
  classical
  let f := chainRank S R
  have H : ∀ x∈S,f x∈Finset.range M₁ := fun x hx=>
    Finset.mem_range.mpr (chainRank_lt_bound S R M₁ hfirst x hx)
  have hF (j : ℕ) (_ : j∈Finset.range M₁) : (S.filter fun x=>f x=j).card≤M₂ := by
    apply hsecond _ (Finset.filter_subset _ _)
    intro x hx y hy hne
    obtain ⟨hx,hxr⟩ := Finset.mem_filter.mp hx
    obtain ⟨hy,hyr⟩ := Finset.mem_filter.mp hy
    apply hbridge x hx y hy hne
    · intro h
      have hh := chainRank_strict S R M₁ htrans hfirst x y hx hy h
      change f y<f x at hh
      omega
    · intro h
      have hh := chainRank_strict S R M₁ htrans hfirst y x hy hx h
      change f x<f y at hh
      omega
  simpa only [Finset.card_range,Nat.mul_comm] using
    Finset.card_le_mul_card_image_of_maps_to H M₂ hF

#print axioms two_packing_rank_bound
end KpzJumpAudit
