import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push

noncomputable section
open Classical Finset
namespace KpzJumpAudit

/-- A nondecreasing ancestor map whose ancestors are at most n to the
left of their terminal has exactly one rightmost terminal for each
surviving origin, with no assumption of strictly increasing paths. -/
theorem ancestor_exit_unique (a : ℤ→ℤ) (ha : Monotone a) (n : ℕ)
    (hb : ∀ x,a x≤x ∧ x≤a x+n) (y : ℤ) :
    (∃ x,a x=y) ↔ ∃! x : ℤ, x∈Finset.Icc y (y+n) ∧ a x=y ∧ y<a (x+1) := by
  constructor
  · rintro ⟨x,hx⟩
    let S := (Finset.Icc y (y+n)).filter (fun t=>a t=y)
    have hs : x∈S := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_Icc.mpr ?_,hx⟩
      have H := hb x
      omega
    let z := S.max' ⟨x,hs⟩
    have hz := Finset.max'_mem S ⟨x,hs⟩
    obtain ⟨hzin,hza⟩ := Finset.mem_filter.mp hz
    change z∈Finset.Icc y (y+n) at hzin
    change a z=y at hza
    have hn : y<a (z+1) := by
      have hm := ha (show z≤z+1 by omega)
      by_contra! H
      have he : a (z+1)=y := by omega
      have hb' := hb (z+1)
      have hm' : z+1∈S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (by omega),he⟩
      have hmax := Finset.le_max' S (z+1) hm'
      omega
    refine ⟨z,⟨hzin,hza,hn⟩,?_⟩
    intro w hw
    obtain ⟨hwin,hwa,hwn⟩ := hw
    rcases lt_trichotomy w z with h|h|h
    · have hh := ha (show w+1≤z by omega)
      omega
    · exact h
    · have hh := ha (show z+1≤w by omega)
      omega
  · rintro ⟨x,hx,_⟩
    exact ⟨x,hx.2.1⟩

/-- Exact discrete mass transport identity for source y, prior to
taking expectations under spatially stationary increments. -/
theorem ancestor_survival_sum (a : ℤ→ℤ) (ha : Monotone a) (n : ℕ)
    (hb : ∀ x,a x≤x ∧ x≤a x+n) (y : ℤ) :
    (if ∃ x,a x=y then (1:ℕ) else 0)=
      ∑ x∈Finset.Icc y (y+n),if a x=y ∧ y<a (x+1) then 1 else 0 := by
  by_cases hs : ∃ x,a x=y
  · obtain ⟨z,hz,hu⟩ := (ancestor_exit_unique a ha n hb y).mp hs
    rw [if_pos hs,Finset.sum_eq_single z]
    · simp [hz.2]
    · intro w hw hwz
      have hno : ¬(a w=y ∧ y<a (w+1)) := fun h=>hwz (hu w ⟨hw,h⟩)
      simp [hno]
    · exact fun H=>False.elim (H hz.1)
  · rw [if_neg hs]
    symm
    apply Finset.sum_eq_zero
    intro x hx
    simp [show a x≠y from fun h=>hs ⟨x,h⟩]

/-- At terminal x, the exiting origin is the ancestor at x itself;
at most one such origin sends mass through this terminal boundary. -/
theorem ancestor_change_sum (a : ℤ→ℤ) (ha : Monotone a) (n : ℕ)
    (hb : ∀ x,a x≤x ∧ x≤a x+n) (x : ℤ) :
    (if a x≠a (x+1) then (1:ℕ) else 0)=
      ∑ y∈Finset.Icc (x-n) x,if a x=y ∧ y<a (x+1) then 1 else 0 := by
  have hmem : a x∈Finset.Icc (x-n) x := by
    apply Finset.mem_Icc.mpr
    have := hb x
    omega
  rw [Finset.sum_eq_single (a x)]
  · have hh := ha (show x≤x+1 by omega)
    by_cases he : a x=a (x+1)
    · simp [he]
    · have hlt : a x<a (x+1) := lt_of_le_of_ne hh he
      simp [he,hlt]
  · intro y hy hne
    simp [Ne.symm hne]
  · exact fun H=>False.elim (H hmem)

#print axioms ancestor_exit_unique
#print axioms ancestor_survival_sum
#print axioms ancestor_change_sum
end KpzJumpAudit
