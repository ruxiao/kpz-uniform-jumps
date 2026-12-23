module

public import LPP.Profile.Ancestor

/-!
# Time and space shifts of finite profile updates, pp. 52–54

An ancestor through several layers can be read off successively through
two shorter blocks. Both time concatenation and spatial covariance hold
on the tied configurations as well.
-/

@[expose] public section
noncomputable section
open Set

namespace LPP.Profile

variable (w : ℕ → Row) (s t : ℕ) (h : Row) (i j : ℤ)

theorem Qs_add :
    Qs w (s+t) h = Qs (fun n => w (s+n)) t (Qs w s h) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Nat.add_succ, Qs_succ, ih]; rfl

theorem ancestor_add :
    ancestor w (s+t) h i =
      ancestor w s h (ancestor (fun n => w (s+n)) t (Qs w s h) i) := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    rw [Nat.add_succ, ancestor_succ, Qs_add, ih, ih, ancestor_succ]
    split <;> rfl

theorem ancestor_cons :
    ancestor w (s+1) h i =
      ancestor w 1 h (ancestor (fun t => w (t+1)) s (update (w 0) h) i) := by
  rw [Nat.add_comm s 1, ancestor_add]
  simp only [Nat.add_comm 1, Qs_succ, Qs_zero]

theorem Qs_spatial :
    Qs (fun t k => w t (k+j)) s (fun k => h (k+j)) i = Qs w s h (i+j) := by
  induction s generalizing i with
  | zero => rfl
  | succ s ih =>
    simp only [Qs_succ,update,ih,show i-1+j = i+j-1 by omega]

theorem ancestor_spatial :
    ancestor (fun t k => w t (k+j)) s (fun k => h (k+j)) i + j =
      ancestor w s h (i+j) := by
  induction s generalizing i with
  | zero => rfl
  | succ s ih =>
    rw [ancestor_succ, ancestor_succ, Qs_spatial, Qs_spatial,
      show i-1+j = i+j-1 by omega]
    split
    · simpa only [show i-1+j = i+j-1 by omega] using ih (i-1)
    · exact ih i

theorem Qs_pin : Qs w s (pin h) = fun k => Qs w s h k - h 0 :=
  Qs_add_const w s h (-h 0)

theorem ancestor_pin : ancestor w s (pin h) = ancestor w s h :=
  ancestor_add_const w s h (-h 0)

theorem pin_Qs_pin : pin (Qs w s (pin h)) = pin (Qs w s h) := by
  rw [Qs_pin]
  funext k
  simp only [pin, sub_sub_sub_cancel_right]

/-- Only sites in the two backward cones are needed, including when
one of the maximizing paths is tied. -/
theorem Qs_ancestor_congr {w w' : ℕ → Row} {h h' : Row} {s : ℕ} {i : ℤ}
    (hw : ∀ n < s, EqOn (w n) (w' n) (Icc (i-s+n+1) i))
    (hh : EqOn h h' (Icc (i-s) i)) :
    Qs w s h i = Qs w' s h' i ∧ ancestor w s h i = ancestor w' s h' i := by
  induction s generalizing i with
  | zero => exact ⟨hh (by simp),rfl⟩
  | succ s ih =>
    have hp (k : ℤ) (hk : i-1 ≤ k) (hk' : k ≤ i) :
        Qs w s h k = Qs w' s h' k ∧ ancestor w s h k = ancestor w' s h' k := by
      apply ih
      · intro n hn m hm
        rw [mem_Icc] at hm
        exact hw n (by omega) (mem_Icc.mpr (by omega))
      · intro m hm
        rw [mem_Icc] at hm
        exact hh (mem_Icc.mpr (by omega))
    obtain ⟨hl,ha⟩ := hp (i-1) le_rfl (by omega)
    obtain ⟨hr,hb⟩ := hp i (by omega) le_rfl
    have he : w s i = w' s i := hw s (by omega) (mem_Icc.mpr (by omega))
    simp only [Qs_succ, update, ancestor_succ, he, hl, hr, ha, hb, and_self]

end LPP.Profile
