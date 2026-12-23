import Mathlib.Data.Nat.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push
import Mathlib.Tactic.NormNum

noncomputable section
namespace KpzJumpAudit

/-- Padded finite dynamic programming with arbitrary initial profile.
The input profile need not have a density; ties choose the left (smaller-position)
predecessor deterministically, as in the manuscript. -/
def layerValue (Z : ℕ→ℝ) (ω : ℕ→ℕ→ℝ) (b d : ℝ) : ℕ→ℕ→ℝ
| 0,x => Z x
| t+1,x => (if x=0 then layerValue Z ω b d t x else
    max (layerValue Z ω b d t x) (layerValue Z ω b d t (x-1)-d)) + ω (t+1) x-b

def layerParent (Z : ℕ→ℝ) (ω : ℕ→ℕ→ℝ) (b d : ℝ) (t x : ℕ) : ℕ :=
  if x=0 ∨ layerValue Z ω b d t (x-1)-d < layerValue Z ω b d t x then x else x-1

theorem layerParent_step (Z : ℕ→ℝ) (ω : ℕ→ℕ→ℝ) (b d : ℝ) (t x : ℕ) :
    layerParent Z ω b d t x≤x ∧ x≤layerParent Z ω b d t x+1 := by
  unfold layerParent
  split <;> omega

theorem layerValue_parent (Z : ℕ→ℝ) (ω : ℕ→ℕ→ℝ) (b d : ℝ) (t x : ℕ) :
    let y := layerParent Z ω b d t x
    layerValue Z ω b d (t+1) x=layerValue Z ω b d t y+ω (t+1) x-b-d*((x:ℝ)-y) := by
  dsimp only
  by_cases hx : x=0
  · subst x
    simp [layerValue,layerParent]
  · by_cases hcmp : layerValue Z ω b d t (x-1)-d < layerValue Z ω b d t x
    · simp [layerValue,layerParent,hx,hcmp,max_eq_left hcmp.le]
    · have hcmp' := le_of_not_gt hcmp
      simp only [layerValue,layerParent,hx,false_or,hcmp,ite_false,max_eq_right hcmp']
      rw [Nat.cast_sub (by omega : 1≤x)]
      push_cast
      ring

theorem layerValue_step_ge (Z : ℕ→ℝ) (ω : ℕ→ℕ→ℝ) (b d : ℝ) (t x y : ℕ)
    (h : y≤x ∧ x≤y+1) :
    layerValue Z ω b d t y+ω (t+1) x-b-d*((x:ℝ)-y)≤layerValue Z ω b d (t+1) x := by
  rw [layerValue]
  by_cases hxy : x=y
  · subst y
    by_cases hx : x=0
    · simp [hx]
    · rw [if_neg hx]
      simp only [sub_self,mul_zero,sub_zero]
      linarith only [le_max_left (layerValue Z ω b d t x) (layerValue Z ω b d t (x-1)-d)]
  · have hy : y=x-1 := by omega
    have hx : x≠0 := by omega
    rw [if_neg hx,hy,Nat.cast_sub (by omega : 1≤x)]
    push_cast
    linarith only [le_max_right (layerValue Z ω b d t x) (layerValue Z ω b d t (x-1)-d)]

def backChain (P : ℕ→ℕ→ℕ) (n x : ℕ) : ℕ→ℕ
| 0 => x
| k+1 => P (n-(k+1)) (backChain P n x k)

def winningPosition (P : ℕ→ℕ→ℕ) (n x t : ℕ) : ℕ := backChain P n x (n-t)

theorem winningPosition_end (P : ℕ→ℕ→ℕ) (n x : ℕ) :
    winningPosition P n x n=x := by simp [winningPosition,backChain]

theorem winningPosition_parent (P : ℕ→ℕ→ℕ) (n x t : ℕ) (ht : t<n) :
    winningPosition P n x t=P t (winningPosition P n x (t+1)) := by
  unfold winningPosition
  have he : n-t=(n-(t+1))+1 := by omega
  conv_lhs => rw [he,backChain]
  have h : n-(n-(t+1)+1)=t := by omega
  rw [h]

def chainAncestor (P : ℕ→ℕ→ℕ) : ℕ→ℕ→ℕ
| 0,x => x
| t+1,x => chainAncestor P t (P t x)

theorem chainAncestor_invariant (P : ℕ→ℕ→ℕ) (n x t : ℕ) (ht : t≤n) :
    chainAncestor P t (winningPosition P n x t)=winningPosition P n x 0 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [chainAncestor,←winningPosition_parent P n x t (by omega)]
    exact ih (by omega)

/-- Distinct deterministic ancestors imply disjoint chosen chains at
every time, even for initial configurations with exact ties. -/
theorem distinct_ancestor_chains (P : ℕ→ℕ→ℕ) (n x y : ℕ)
    (h : winningPosition P n x 0≠winningPosition P n y 0) (t : ℕ) (ht : t≤n) :
    winningPosition P n x t≠winningPosition P n y t := by
  intro he
  apply h
  rw [←chainAncestor_invariant P n x t ht,←chainAncestor_invariant P n y t ht,he]

#print axioms layerValue_parent
#print axioms layerValue_step_ge
#print axioms distinct_ancestor_chains
end KpzJumpAudit
