import JumpPredecessorChains
import Mathlib.Algebra.Order.BigOperators.Group.Finset

noncomputable section
open Finset
open scoped BigOperators
namespace KpzJumpAudit

theorem winningPosition_step (Z : ℕ→ℝ) (ω : ℕ→ℕ→ℝ) (b d : ℝ) (n x t : ℕ) (ht : t<n) :
    let P := layerParent Z ω b d
    winningPosition P n x t≤winningPosition P n x (t+1) ∧
    winningPosition P n x (t+1)≤winningPosition P n x t+1 := by
  dsimp only
  have h := layerParent_step Z ω b d t (winningPosition (layerParent Z ω b d) n x (t+1))
  rw [←winningPosition_parent (layerParent Z ω b d) n x t ht] at h
  exact h

theorem winningPosition_interval (Z : ℕ→ℝ) (ω : ℕ→ℕ→ℝ) (b d : ℝ) (n x t : ℕ) (ht : t≤n) :
    let P := layerParent Z ω b d
    winningPosition P n x 0≤winningPosition P n x t ∧
    winningPosition P n x t≤winningPosition P n x 0+t ∧ winningPosition P n x t≤x := by
  dsimp only
  let P := layerParent Z ω b d
  have hmono (i j : ℕ) (hij : i≤j) (hj : j≤n) :
      winningPosition P n x i≤winningPosition P n x j ∧
      winningPosition P n x j≤winningPosition P n x i+(j-i) := by
    induction j generalizing i with
    | zero =>
      have he : i=0 := by omega
      subst i
      simp
    | succ j ih =>
      rcases lt_or_eq_of_le hij with h|rfl
      · have H := ih i (by omega) (by omega)
        have H' := winningPosition_step Z ω b d n x j (by omega)
        change winningPosition P n x j≤winningPosition P n x (j+1) ∧
          winningPosition P n x (j+1)≤winningPosition P n x j+1 at H'
        omega
      · simp
  have h1 := hmono 0 t (Nat.zero_le _) ht
  have h2 := (hmono t n ht le_rfl).1
  rw [winningPosition_end] at h2
  exact ⟨h1.1,by simpa using h1.2,h2⟩

/-- Real dynamic value is the actual accumulated score of the uniquely
tie-broken chain, plus its initial input. -/
theorem winningPosition_value (Z : ℕ→ℝ) (ω : ℕ→ℕ→ℝ) (b d : ℝ) (n x t : ℕ) (ht : t≤n) :
    let P := layerParent Z ω b d
    layerValue Z ω b d t (winningPosition P n x t)=
      Z (winningPosition P n x 0)+
      ∑ j∈Finset.range t, (ω (j+1) (winningPosition P n x (j+1))-b-
        d*((winningPosition P n x (j+1):ℝ)-winningPosition P n x j)) := by
  dsimp only
  let P := layerParent Z ω b d
  induction t with
  | zero => simp [layerValue]
  | succ t ih =>
    have h := layerValue_parent Z ω b d t (winningPosition P n x (t+1))
    dsimp only at h
    have he : layerParent Z ω b d t (winningPosition P n x (t+1))=winningPosition P n x t :=
      (winningPosition_parent P n x t (by omega)).symm
    rw [he] at h
    have h' := ih (by omega)
    rw [Finset.sum_range_succ]
    change layerValue Z ω b d (t+1) (winningPosition P n x (t+1))=_
    rw [h,h']
    ring

/-- Every competing admissible sequence is dominated by this dynamic
value at each step, without freeness or randomness assumptions. -/
theorem layerValue_dominates (Z : ℕ→ℝ) (ω : ℕ→ℕ→ℝ) (b d : ℝ) (n : ℕ)
    (x : ℕ→ℕ) (hstep : ∀ t<n,x t≤x (t+1) ∧ x (t+1)≤x t+1) :
    Z (x 0)+∑ j∈Finset.range n,(ω (j+1) (x (j+1))-b-d*((x (j+1):ℝ)-x j))≤
      layerValue Z ω b d n (x n) := by
  induction n with
  | zero => simp [layerValue]
  | succ n ih =>
    have h := ih (fun t ht=>hstep t (by omega))
    have h' := layerValue_step_ge Z ω b d n (x (n+1)) (x n) (hstep n (by omega))
    rw [Finset.sum_range_succ]
    linarith

#print axioms winningPosition_interval
#print axioms winningPosition_value
#print axioms layerValue_dominates
end KpzJumpAudit
