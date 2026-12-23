import JumpPredecessorChains

noncomputable section
namespace KpzJumpAudit

/-- The unrestricted two-sided dynamic programming model, with
exactly the same left tie-breaking rule as the finite winners. -/
def intValue (Z : ℤ→ℝ) (ω : ℕ→ℤ→ℝ) (b d : ℝ) : ℕ→ℤ→ℝ
| 0,x => Z x
| t+1,x => max (intValue Z ω b d t x) (intValue Z ω b d t (x-1)-d)+ω (t+1) x-b

def intParent (Z : ℤ→ℝ) (ω : ℕ→ℤ→ℝ) (b d : ℝ) (t : ℕ) (x : ℤ) : ℤ :=
  if intValue Z ω b d t (x-1)-d < intValue Z ω b d t x then x else x-1

def intAncestor (Z : ℤ→ℝ) (ω : ℕ→ℤ→ℝ) (b d : ℝ) : ℕ→ℤ→ℤ
| 0,x => x
| t+1,x => intAncestor Z ω b d t (intParent Z ω b d t x)

theorem intValue_shift (Z : ℤ→ℝ) (ω : ℕ→ℤ→ℝ) (b d q : ℝ) (a : ℤ) :
    ∀ t x, intValue (fun y=>Z (y+a)-q) (fun t y=>ω t (y+a)) b d t x =
      intValue Z ω b d t (x+a)-q := by
  intro t
  induction t with
  | zero => intro x; rfl
  | succ t ih =>
    intro x
    rw [intValue,intValue,ih,ih,show x-1+a=x+a-1 by omega]
    rw [show intValue Z ω b d t (x+a-1)-q-d=intValue Z ω b d t (x+a-1)-d-q by ring]
    rw [max_sub_sub_right]
    ring

theorem intParent_shift (Z : ℤ→ℝ) (ω : ℕ→ℤ→ℝ) (b d q : ℝ) (a : ℤ) (t : ℕ) (x : ℤ) :
    intParent (fun y=>Z (y+a)-q) (fun t y=>ω t (y+a)) b d t x+a =
      intParent Z ω b d t (x+a) := by
  unfold intParent
  simp only [intValue_shift,show x-1+a=x+a-1 by omega]
  by_cases hc : intValue Z ω b d t (x+a-1)-d < intValue Z ω b d t (x+a)
  · have hc' : intValue Z ω b d t (x+a-1)-q-d < intValue Z ω b d t (x+a)-q := by linarith
    simp [hc,hc']
  · have hc' : ¬intValue Z ω b d t (x+a-1)-q-d < intValue Z ω b d t (x+a)-q := by
      intro h;apply hc;linarith
    simp [hc,hc']
    omega

/-- Additive reanchoring of the initial profile cancels identically
in the choice of ancestors. Spatial translations commute with
actual tie-broken ancestry, including inputs with atoms. -/
theorem intAncestor_shift (Z : ℤ→ℝ) (ω : ℕ→ℤ→ℝ) (b d q : ℝ) (a : ℤ) :
    ∀ t x,intAncestor (fun y=>Z (y+a)-q) (fun t y=>ω t (y+a)) b d t x+a =
      intAncestor Z ω b d t (x+a) := by
  intro t
  induction t with
  | zero => intro x; rfl
  | succ t ih =>
    intro x
    rw [intAncestor,intAncestor,ih,intParent_shift]

theorem intParent_bounds (Z : ℤ→ℝ) (ω : ℕ→ℤ→ℝ) (b d : ℝ) (t : ℕ) (x : ℤ) :
    intParent Z ω b d t x≤x ∧ x≤intParent Z ω b d t x+1 := by
  unfold intParent
  split <;> omega

theorem intParent_monotone (Z : ℤ→ℝ) (ω : ℕ→ℤ→ℝ) (b d : ℝ) (t : ℕ) :
    Monotone (intParent Z ω b d t) := by
  intro x y h
  rcases lt_or_eq_of_le h with h|rfl
  · have H := intParent_bounds Z ω b d t x
    have H' := intParent_bounds Z ω b d t y
    omega
  · exact le_rfl

theorem intAncestor_monotone (Z : ℤ→ℝ) (ω : ℕ→ℤ→ℝ) (b d : ℝ) :
    ∀ t,Monotone (intAncestor Z ω b d t) := by
  intro t
  induction t with
  | zero => exact monotone_id
  | succ t ih =>
    intro x y h
    exact ih (intParent_monotone Z ω b d t h)

theorem intAncestor_bounds (Z : ℤ→ℝ) (ω : ℕ→ℤ→ℝ) (b d : ℝ) :
    ∀ t x,intAncestor Z ω b d t x≤x ∧ x≤intAncestor Z ω b d t x+t := by
  intro t
  induction t with
  | zero => intro x; simp [intAncestor]
  | succ t ih =>
    intro x
    have H := intParent_bounds Z ω b d t x
    have H' := ih (intParent Z ω b d t x)
    change intAncestor Z ω b d t (intParent Z ω b d t x)≤x ∧
      x≤intAncestor Z ω b d t (intParent Z ω b d t x)+(t+1)
    omega

#print axioms intAncestor_shift
#print axioms intAncestor_monotone
#print axioms intAncestor_bounds
end KpzJumpAudit
