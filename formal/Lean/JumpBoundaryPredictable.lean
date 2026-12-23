import JumpCompetitionBoundary
import Mathlib.Tactic.Linarith

noncomputable section
namespace KpzJumpAudit

/-- The initial simultaneous layer is divided by a deterministic
boundary if each priced source can reach only its own side. -/
theorem separated_support_boundary (A C : ℤ→Score) (B : ℤ)
    (hA : ∀ x≥B, A x=⊥) (hC : ∀ x<B, C x=⊥) :
    ColorBoundary A C B := by
  refine ⟨?_,?_⟩
  · intro x hx;rw [hC x hx];exact bot_le
  · intro x hx
    rw [hA x hx]
    by_cases h : C x=⊥
    · exact Or.inr ⟨rfl,h⟩
    · exact Or.inl (bot_lt_iff_ne_bot.mpr h)

/-- Starting at (0,0) and (r,-u), in antidiagonal time and horizontal
space the two reachable intervals are disjoint at the first common
layer max(0,r-u). The threshold r can be used before that layer too. -/
theorem first_common_layer_separated (r u : ℤ) (hr : 0<r) (hu : 0<u)
    (e : ℤ) (he : e=max 0 (r-u)) :
    e<r ∧ 0≤e ∧ r≤r+(e-(r-u)) := by omega

theorem evolveScores_prefix (A : ℤ→Score) (w w' : ℕ→ℤ→ℝ)
    (n : ℕ) (h : ∀ i<n, w i=w' i) :
    evolveScores A w n=evolveScores A w' n := by
  induction n with
  |zero => rfl
  |succ n ih =>
    simp only [evolveScores]
    rw [h n (by omega),ih (fun i hi=>h i (by omega))]

/-- The actual recursive winner frontier is a function only of the
weights of the already-counted departure layers. -/
theorem evolveBoundary_prefix (A C : ℤ→Score) (w w' : ℕ→ℤ→ℝ) (B : ℤ)
    (n : ℕ) (h : ∀ i<n, w i=w' i) :
    evolveBoundary A C w B n=evolveBoundary A C w' B n := by
  induction n with
  |zero=>rfl
  |succ n ih =>
    simp only [evolveBoundary]
    have hn : ∀ i<n,w i=w' i := fun i hi=>h i (by omega)
    rw [evolveScores_prefix A w w' n hn,evolveScores_prefix C w w' n hn,
      h n (by omega),ih hn]

theorem evolveBoundary_monotone (A C : ℤ→Score) (w : ℕ→ℤ→ℝ) (B : ℤ) :
    Monotone (evolveBoundary A C w B) :=
  monotone_nat_of_le_succ fun n => (evolveBoundary_increments A C w B n).1

#print axioms separated_support_boundary
#print axioms evolveBoundary_prefix
end KpzJumpAudit
