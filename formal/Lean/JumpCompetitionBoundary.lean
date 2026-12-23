import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

noncomputable section
namespace KpzJumpAudit

abbrev Score := WithBot ℝ

/-- To the left of B the left score wins ties. At or to the right
of B the right score strictly wins at any reachable site. Here
unreachable is represented by both scores equal to bottom. -/
def ColorBoundary (A C : ℤ→Score) (B : ℤ) : Prop :=
    (∀ x<B,C x≤A x) ∧ (∀ x≥B,A x<C x ∨ (A x=⊥ ∧ C x=⊥))

/-- Unreachable points stay bottom. The real added weight is common
to both colors at the predecessor (departure scoring). -/
def departureStep (w : ℤ→ℝ) (A : ℤ→Score) (x : ℤ) : Score :=
    max (A (x-1)+(w (x-1):Score)) (A x+(w x:Score))

theorem right_or_bot_add (a c : Score) (w : ℝ) (h : a<c ∨ (a=⊥ ∧ c=⊥)) :
    a+(w:Score)<c+(w:Score) ∨
      (a+(w:Score)=⊥ ∧ c+(w:Score)=⊥) := by
  rcases h with h|⟨ha,hc⟩
  · exact Or.inl (WithBot.add_lt_add_right (by simp) h)
  · simp [ha,hc]

theorem right_or_bot_max (a c a' c' : Score)
    (h : a<c ∨ (a=⊥ ∧ c=⊥)) (h' : a'<c' ∨ (a'=⊥ ∧ c'=⊥)) :
    max a a'<max c c' ∨ (max a a'=⊥ ∧ max c c'=⊥) := by
  rcases h with hac|⟨ha,hc⟩ <;> rcases h' with hac'|⟨ha',hc'⟩
  · exact Or.inl (max_lt (hac.trans_le (le_max_left _ _)) (hac'.trans_le (le_max_right _ _)))
  · exact Or.inl (by simpa [ha',hc'] using hac)
  · exact Or.inl (by simpa [ha,hc] using hac')
  · exact Or.inr (by simp [ha,hc,ha',hc'])

/-- Actual max-plus competition update preserves the threshold property.
Only the threshold site can receive competing colors. Its updated
color selects the new boundary B or B+1. This includes gaps where
both sources are unreachable, without treating missing scores as zero. -/
theorem colorBoundary_step (A C : ℤ→Score) (w : ℤ→ℝ) (B : ℤ)
    (h : ColorBoundary A C B) :
    ∃ B' : ℤ, (B'=B ∨ B'=B+1) ∧
      ColorBoundary (departureStep w A) (departureStep w C) B' := by
  have hleft (x : ℤ) (hx : x<B) : departureStep w C x≤departureStep w A x := by
    unfold departureStep
    exact max_le_max (add_le_add_left (h.1 (x-1) (by omega)) _)
      (add_le_add_left (h.1 x hx) _)
  have hright (x : ℤ) (hx : B+1≤x) :
      departureStep w A x<departureStep w C x ∨
      (departureStep w A x=⊥ ∧ departureStep w C x=⊥) := by
    unfold departureStep
    exact right_or_bot_max _ _ _ _
      (right_or_bot_add _ _ _ (h.2 (x-1) (by omega)))
      (right_or_bot_add _ _ _ (h.2 x (by omega)))
  by_cases hwin : departureStep w A B < departureStep w C B
  · refine ⟨B,Or.inl rfl,hleft,?_⟩
    intro x hx
    by_cases he : x=B
    · subst x
      exact Or.inl hwin
    · exact hright x (by omega)
  · refine ⟨B+1,Or.inr rfl,?_,hright⟩
    intro x hx
    by_cases he : x=B
    · subst x
      exact le_of_not_gt hwin
    · exact hleft x (by omega)

/-- Select an actual boundary recursively from the two evolving scores.
The only initial input is a threshold for the first common layer. -/
def boundaryNext (A C : ℤ→Score) (w : ℤ→ℝ) (B : ℤ) : ℤ :=
  if departureStep w A B < departureStep w C B then B else B+1

theorem boundaryNext_bounds (A C : ℤ→Score) (w : ℤ→ℝ) (B : ℤ) :
    B≤boundaryNext A C w B ∧ boundaryNext A C w B≤B+1 := by
  unfold boundaryNext
  split <;> omega

theorem colorBoundary_next (A C : ℤ→Score) (w : ℤ→ℝ) (B : ℤ)
    (h : ColorBoundary A C B) :
    ColorBoundary (departureStep w A) (departureStep w C) (boundaryNext A C w B) := by
  have hleft (x : ℤ) (hx : x<B) : departureStep w C x≤departureStep w A x := by
    unfold departureStep
    exact max_le_max (add_le_add_left (h.1 (x-1) (by omega)) _)
      (add_le_add_left (h.1 x hx) _)
  have hright (x : ℤ) (hx : B+1≤x) :
      departureStep w A x<departureStep w C x ∨
      (departureStep w A x=⊥ ∧ departureStep w C x=⊥) := by
    unfold departureStep
    exact right_or_bot_max _ _ _ _
      (right_or_bot_add _ _ _ (h.2 (x-1) (by omega)))
      (right_or_bot_add _ _ _ (h.2 x (by omega)))
  unfold boundaryNext
  split
  · rename_i hwin
    refine ⟨hleft,?_⟩
    intro x hx
    by_cases he : x=B
    · subst x
      exact Or.inl hwin
    · exact hright x (by omega)
  · rename_i hwin
    refine ⟨?_,hright⟩
    intro x hx
    by_cases he : x=B
    · subst x
      exact le_of_not_gt hwin
    · exact hleft x (by omega)

def evolveScores (A : ℤ→Score) (w : ℕ→ℤ→ℝ) : ℕ→ℤ→Score
  | 0 => A
  | n+1 => departureStep (w n) (evolveScores A w n)

def evolveBoundary (A C : ℤ→Score) (w : ℕ→ℤ→ℝ) (B : ℤ) : ℕ→ℤ
  | 0=>B
  | n+1=>boundaryNext (evolveScores A w n) (evolveScores C w n) (w n) (evolveBoundary A C w B n)

theorem evolveBoundary_valid (A C : ℤ→Score) (w : ℕ→ℤ→ℝ) (B : ℤ)
    (h : ColorBoundary A C B) (n : ℕ) :
    ColorBoundary (evolveScores A w n) (evolveScores C w n) (evolveBoundary A C w B n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact colorBoundary_next _ _ _ _ ih

theorem evolveBoundary_increments (A C : ℤ→Score) (w : ℕ→ℤ→ℝ) (B : ℤ) (n : ℕ) :
    evolveBoundary A C w B n≤evolveBoundary A C w B (n+1) ∧
    evolveBoundary A C w B (n+1)≤evolveBoundary A C w B n+1 :=
  boundaryNext_bounds _ _ _ _

#print axioms colorBoundary_step
#print axioms evolveBoundary_valid
#print axioms evolveBoundary_increments
end KpzJumpAudit
