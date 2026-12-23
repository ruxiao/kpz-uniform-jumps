module

public import LPP.Profile.Basic

/-!
# Finite updates and maximizing ancestors, pp. 52–53

The weights are indexed by update time, starting at zero. At each step
a tie between predecessors is resolved in favor of the left predecessor.
This yields a monotone family of ancestors even on tied configurations.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace LPP.Profile

/-- Apply the weight rows numbered `0,...,s-1`, in that order. -/
def Qs (w : ℕ → Row) : ℕ → Row → Row
  | 0, h => h
  | s+1, h => update (w s) (Qs w s h)

/-- The leftmost maximizing input site of the output at `i`. -/
def ancestor (w : ℕ → Row) : ℕ → Row → ℤ → ℤ
  | 0, _, i => i
  | s+1, h, i =>
    if Qs w s h i ≤ Qs w s h (i-1) then ancestor w s h (i-1) else ancestor w s h i

variable (w : ℕ → Row) (s : ℕ) (h : Row) (i : ℤ)

@[simp] theorem Qs_zero : Qs w 0 h = h := rfl

theorem Qs_succ : Qs w (s+1) h = update (w s) (Qs w s h) := rfl

theorem Qs_cons : Qs w (s+1) h = Qs (fun t => w (t+1)) s (update (w 0) h) := by
  induction s with
  | zero => rfl
  | succ s ih => rw [Qs_succ, ih]; rfl

@[simp] theorem ancestor_zero : ancestor w 0 h i = i := rfl

theorem ancestor_succ : ancestor w (s+1) h i =
    if Qs w s h i ≤ Qs w s h (i-1) then ancestor w s h (i-1) else ancestor w s h i := rfl

theorem ancestor_mem : ancestor w s h i ∈ Icc (i-s) i := by
  induction s generalizing i with
  | zero => simp
  | succ s ih =>
    rw [ancestor_succ, mem_Icc]
    split
    · obtain ⟨hl,hu⟩ := ih (i-1)
      omega
    · obtain ⟨hl,hu⟩ := ih i
      omega

theorem ancestor_mono : Monotone (ancestor w s h) := by
  induction s with
  | zero => exact monotone_id
  | succ s ih =>
    intro i j hij
    rcases hij.eq_or_lt with rfl | hlt
    · exact le_rfl
    rw [ancestor_succ, ancestor_succ]
    split_ifs <;> apply ih <;> omega

theorem Qs_add_const (c : ℝ) :
    Qs w s (fun k => h k + c) = fun k => Qs w s h k + c := by
  induction s with
  | zero => rfl
  | succ s ih => rw [Qs_succ, ih, update_add_const]; rfl

theorem ancestor_add_const (c : ℝ) :
    ancestor w s (fun k => h k + c) = ancestor w s h := by
  induction s with
  | zero => rfl
  | succ s ih =>
    funext k
    simp only [ancestor_succ, ih, Qs_add_const, add_le_add_iff_right]

theorem Qs_mono : Monotone (Qs w s) := by
  induction s with
  | zero => exact monotone_id
  | succ s ih =>
    intro f g hfg j
    exact add_le_add le_rfl (max_le_max (ih hfg (j-1)) (ih hfg j))

section Measurability

variable {Ω : Type*} [MeasurableSpace Ω] {W : Ω → ℕ → Row} {H : Ω → Row}

@[fun_prop] theorem measurable_Qs_comp (hw : Measurable W) (hh : Measurable H) (s : ℕ) :
    Measurable (fun a => Qs (W a) s (H a)) := by
  induction s with
  | zero => exact hh
  | succ s ih => exact measurable_update.comp (((measurable_pi_apply s).comp hw).prodMk ih)

@[fun_prop] theorem measurable_ancestor_comp (hw : Measurable W) (hh : Measurable H)
    (s : ℕ) (i : ℤ) : Measurable (fun a => ancestor (W a) s (H a) i) := by
  induction s generalizing i with
  | zero => exact measurable_const
  | succ s ih =>
    have hm (k : ℤ) := (measurable_pi_apply k).comp (measurable_Qs_comp hw hh s)
    exact Measurable.ite (measurableSet_le (hm i) (hm (i-1))) (ih (i-1)) (ih i)

theorem measurable_Qs (s : ℕ) :
    Measurable (fun a : (ℕ → Row) × Row => Qs a.1 s a.2) :=
  measurable_Qs_comp measurable_fst measurable_snd s

theorem measurable_ancestor (s : ℕ) (i : ℤ) :
    Measurable (fun a : (ℕ → Row) × Row => ancestor a.1 s a.2 i) :=
  measurable_ancestor_comp measurable_fst measurable_snd s i

end Measurability

end LPP.Profile
