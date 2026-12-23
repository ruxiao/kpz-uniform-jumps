import LPP.Profile.Basic

noncomputable section
open Classical LPP.Profile
namespace KpzJumpAudit

/-- A deterministic backward parent with the same tie convention as
the actual recovering profile ancestry. -/
def rowParent (h : Row) (x : ℤ) : ℤ :=
  if h (x-1)<h x then x else x-1

theorem rowParent_order (h g : Row) (hg : ∀ x,h x-h (x-1)≤g x-g (x-1)) (x : ℤ) :
    rowParent h x≤rowParent g x := by
  unfold rowParent
  by_cases h₁ : h (x-1)<h x
  · have h₂ : g (x-1)<g x := by linarith [hg x]
    simp [h₁,h₂]
  · by_cases h₂ : g (x-1)<g x <;> simp [h₁,h₂] <;> omega

theorem rowParent_mono (h : Row) : Monotone (rowParent h) := by
  intro x y hxy
  rcases hxy.eq_or_lt with rfl|hlt
  · exact le_rfl
  · unfold rowParent
    split <;> split <;> omega

theorem row_update_parent (w h : Row) (x : ℤ) :
    update w h x=w x+h (rowParent h x) := by
  unfold update rowParent
  by_cases h₁ : h (x-1)<h x
  · simp [h₁,max_eq_right h₁.le]
  · simp [h₁,max_eq_left (le_of_not_gt h₁)]

/-- At a birth with strict maximizing parents, the difference of
two updated profiles lies strictly between the adjacent old labels.
Otherwise it copies the common parent's label. -/
theorem birth_or_copy (w h g : Row) (hg : ∀ x,h x-h (x-1)≤g x-g (x-1))
    (x : ℤ) (hh : h x≠h (x-1)) (hg' : g x≠g (x-1)) :
    let Z := fun i=>g i-h i
    let Z' := fun i=>update w g i-update w h i
    (rowParent h x=rowParent g x ∧ Z' x=Z (rowParent h x)) ∨
      (rowParent h x=x-1 ∧ rowParent g x=x ∧ Z (x-1)<Z' x ∧ Z' x<Z x) := by
  dsimp only
  by_cases he : rowParent h x=rowParent g x
  · left
    refine ⟨he,?_⟩
    rw [row_update_parent,row_update_parent,he]
    ring
  · right
    have hh' : ¬h (x-1)<h x := by
      intro hh'
      have g' : g (x-1)<g x := by linarith [hg x]
      exact he (by simp [rowParent,hh',g'])
    have hg'' : g (x-1)<g x := by
      by_contra! H
      exact he (by simp [rowParent,hh',not_lt_of_ge H])
    have hstrict : h x<h (x-1) := lt_of_le_of_ne (le_of_not_gt hh') hh
    have hleft : rowParent h x=x-1 := by simp [rowParent,hh']
    have hright : rowParent g x=x := by simp [rowParent,hg'']
    refine ⟨hleft,hright,?_,?_⟩
    · rw [row_update_parent,row_update_parent,hleft,hright]
      linarith
    · rw [row_update_parent,row_update_parent,hleft,hright]
      linarith

#print axioms rowParent_order
#print axioms birth_or_copy
end KpzJumpAudit
