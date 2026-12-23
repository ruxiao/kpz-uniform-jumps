import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith

noncomputable section
namespace KpzJumpAudit

abbrev TimeSite := ℤ × ℤ

/-- The antidiagonal-time coordinate form of moving a right-colored
vertex one vertical step down in the original array. -/
def readShift (b : ℤ → ℤ) (a : TimeSite) : TimeSite :=
  if b a.1 ≤ a.2 then (a.1-1,a.2) else a

/-- The boundary is nondecreasing; thus an unchanged left site cannot
be read a second time from the next layer by a shifted right site. -/
theorem readShift_injective (b : ℤ → ℤ) (hb : Monotone b) :
    Function.Injective (readShift b) := by
  intro a c he
  obtain ⟨t,x⟩ := a
  obtain ⟨s,y⟩ := c
  unfold readShift at he
  dsimp only at he
  split at he <;> split at he
  · have h₁ := congrArg Prod.fst he
    have h₂ := congrArg Prod.snd he
    dsimp only at h₁ h₂
    exact Prod.ext (by omega) h₂
  · rename_i ha hc
    have h₁ := congrArg Prod.fst he
    have h₂ := congrArg Prod.snd he
    dsimp only at h₁ h₂
    have H := hb (show s≤t by omega)
    omega
  · rename_i ha hc
    have h₁ := congrArg Prod.fst he
    have h₂ := congrArg Prod.snd he
    dsimp only at h₁ h₂
    have H := hb (show t≤s by omega)
    omega
  · exact he

/-- If the competition switches from right to left at vertical edge
(t,x)->(t+1,x), the skipped original vertex (t,x) has no preimage
under the whole read shift, not merely under this chosen path. -/
theorem readShift_gap (b : ℤ → ℤ) (t x : ℤ) (hR : b t≤x) (hL : x<b (t+1)) :
    ∀ a : TimeSite, readShift b a ≠ (t,x) := by
  intro a he
  obtain ⟨s,y⟩ := a
  unfold readShift at he
  dsimp only at he
  split at he
  · rename_i h
    have h₁ := congrArg Prod.fst he
    have h₂ := congrArg Prod.snd he
    dsimp only at h₁ h₂
    have hs : s=t+1 := by omega
    rw [hs,h₂] at h
    omega
  · rename_i h
    have h₁ := congrArg Prod.fst he
    have h₂ := congrArg Prod.snd he
    dsimp only at h₁ h₂
    rw [h₁,h₂] at h
    omega

/-- A right-to-left switch cannot be horizontal. The frontier can
advance by at most one horizontal coordinate per time layer. -/
theorem right_left_switch_vertical (b : ℤ → ℤ) (hstep : ∀ t,b (t+1)≤b t+1)
    (t x y : ℤ) (hxy : y=x ∨ y=x+1) (hR : b t≤x) (hL : y<b (t+1)) :
    y=x := by
  rcases hxy with h|h
  · exact h
  · have := hstep t
    omega

/-- Along an admissible nearest-neighbour path, right-to-left switches
have exactly one intervening skipped vertex in the shifted path.
No other type of switch is asserted. -/
theorem shifted_edge (b : ℤ → ℤ) (hstep : ∀ t,b (t+1)≤b t+1)
    (t x y : ℤ) (hxy : y=x ∨ y=x+1) :
    let a := (t,x)
    let c := (t+1,y)
    (b t≤x ∧ y<b (t+1) →
      y=x ∧ readShift b a=(t-1,x) ∧ readShift b c=(t+1,x) ∧
      (∀ z,readShift b z≠(t,x))) ∧
    (b t≤x ∧ b (t+1)≤y →
      (readShift b c).1=(readShift b a).1+1 ∧
      ((readShift b c).2=(readShift b a).2 ∨
       (readShift b c).2=(readShift b a).2+1)) ∧
    (x<b t ∧ y<b (t+1) →
      (readShift b c).1=(readShift b a).1+1 ∧
      ((readShift b c).2=(readShift b a).2 ∨
       (readShift b c).2=(readShift b a).2+1)) := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · rintro ⟨hr,hl⟩
    have hy := right_left_switch_vertical b hstep t x y hxy hr hl
    subst y
    refine ⟨rfl,?_,?_,readShift_gap b t x hr hl⟩
    · simp [readShift,hr]
    · simp [readShift,not_le.mpr hl]
  · rintro ⟨hr,hr'⟩
    simp [readShift,hr,hr',hxy]
  · rintro ⟨hl,hl'⟩
    simp [readShift,not_le.mpr hl,not_le.mpr hl',hxy]

#print axioms readShift_injective
#print axioms readShift_gap
#print axioms shifted_edge
end KpzJumpAudit
