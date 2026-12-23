import JumpBirthCopy
import JumpTiltTraceOrder
import Mathlib.Tactic

noncomputable section
open Classical LPP.Profile
namespace KpzJumpAudit

/-- A path follows the same strict-or-left parent convention at every step. -/
def followsRows (F : ℕ → Row) (n : ℕ) (p : ℕ → ℤ) : Prop :=
  ∀ t < n, p t = rowParent (F t) (p (t+1))

theorem rowParent_best (f g : Row) (x : ℤ) :
    f (rowParent g x) ≤ f (rowParent f x) := by
  unfold rowParent
  by_cases hf : f (x-1) < f x
  · rw [ite_eq_left hf]
    split
    · exact le_rfl
    · exact hf.le
  · rw [ite_eq_right hf]
    split
    · exact le_of_not_gt hf
    · exact le_rfl

theorem rowParent_gap_strict (f g : Row) (x : ℤ)
    (h : rowParent f x ≠ rowParent g x) :
    f (rowParent g x) - g (rowParent g x) <
      f (rowParent f x) - g (rowParent f x) := by
  by_cases hf : f (x-1) < f x <;> by_cases hg : g (x-1) < g x
  all_goals simp only [rowParent, hf, hg, ite_true, ite_false] at h ⊢
  · exact (h rfl).elim
  · linarith [le_of_not_gt hg]
  · linarith [le_of_not_gt hf]
  · exact (h rfl).elim

/-- Comparing the two Bellman equations cancels the common noise.
Different parents at a meeting force a strict gap, including at ties. -/
theorem commonRows_agree (F G : ℕ → Row) (w : ℕ → Row) (p q : ℕ → ℤ) (n : ℕ)
    (hF : ∀ t < n, F (t+1) = update (w t) (F t))
    (hG : ∀ t < n, G (t+1) = update (w t) (G t))
    (hp : followsRows F n p) (hq : followsRows G n q)
    (a b : ℕ) (hab : a ≤ b) (hbn : b ≤ n) (ha : p a = q a) (hb : p b = q b) :
    ∀ t, a ≤ t → t ≤ b → p t = q t := by
  let D := fun t => (F t (p t) - G t (p t)) - (F t (q t) - G t (q t))
  have step (k : ℕ) (hk : k < n) : D (k+1) ≤ D k := by
    dsimp only [D]
    rw [hF k hk,hG k hk,hp k hk,hq k hk]
    simp only [row_update_parent]
    linarith only [rowParent_best (F k) (G k) (q (k+1)),
      rowParent_best (G k) (F k) (p (k+1))]
  have bound (k : ℕ) (hk : a ≤ k) (hkn : k ≤ n) : D k ≤ 0 := by
    induction k with
    | zero =>
      have he : a = 0 := by omega
      rw [he] at ha
      simp [D,ha]
    | succ k ih =>
      by_cases h : a = k+1
      · rw [h] at ha
        simp [D,ha]
      · exact (step k (by omega)).trans (ih (by omega) (by omega))
  induction b with
  | zero =>
    intro t _ ht
    have : t = 0 := by omega
    rwa [this]
  | succ b ih =>
    intro t ht hu
    by_cases he : t = b+1
    · rwa [he]
    have meet : p b = q b := by
      have hp' := hp b (by omega)
      have hq' := hq b (by omega)
      rw [hb] at hp'
      by_contra hne
      rw [hp',hq'] at hne
      have h := bound b (by omega) (by omega)
      dsimp only [D] at h
      rw [hp',hq'] at h
      exact (not_lt_of_ge (sub_nonpos.mp h)) (rowParent_gap_strict (F b) (G b) (q (b+1)) hne)
    exact ih (by omega) (by omega) meet t ht (by omega)

def forwardTrace (F : ℤ → Row) (T : ℕ) (x : ℤ) : ℕ → ℤ :=
  fun t => backTrace F (T-t) (T:ℤ) x

theorem forwardTrace_follows (F : ℤ → Row) (T : ℕ) (x : ℤ) :
    followsRows (fun t => F (t:ℤ)) T (forwardTrace F T x) := by
  intro t ht
  unfold forwardTrace
  rw [show T-t = T-(t+1)+1 by omega, backTrace_succ_last]
  rw [show (T:ℤ)-((T-(t+1):ℕ):ℤ)-1 = (t:ℤ) by omega]

theorem forwardTrace_step (F : ℤ → Row) (T : ℕ) (x : ℤ) (t : ℕ) :
    forwardTrace F T x t ≤ forwardTrace F T x (t+1) ∧
      forwardTrace F T x (t+1) ≤ forwardTrace F T x t + 1 := by
  by_cases ht : t < T
  · rw [forwardTrace_follows F T x t ht]
    unfold rowParent
    split <;> omega
  · simp only [forwardTrace,Nat.sub_eq_zero_of_le (show T ≤ t by omega),
      Nat.sub_eq_zero_of_le (show T ≤ t+1 by omega),backTrace]
    omega

#print axioms commonRows_agree
#print axioms forwardTrace_follows
#print axioms forwardTrace_step
end KpzJumpAudit

