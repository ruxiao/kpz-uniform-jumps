module

public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Approximately additive displacements, p. 42

After subtracting the slope between the endpoints, the error vanishes
at both endpoints. Each cyclic addition costs at most two defects. A
permutation of the residues then cancels all terms except the one being
estimated. The same bound holds after extending up to twice the height.
-/

@[expose] public section
noncomputable section
open Finset

namespace LPP.LowerTail

variable {k : ℕ → ℝ} {m r : ℕ} {D : ℝ}

/-- Rotation by r on the m residues, for r ≤ m. -/
private def rotateHeight (m r s : ℕ) : ℕ :=
  if r + s < m then r + s else r + s - m

private theorem sum_rotateHeight (hr : r ≤ m) (b : ℕ → ℝ) :
    ∑ s ∈ range m, b (rotateHeight m r s) = ∑ s ∈ range m, b s := by
  refine sum_bij (fun s _ ↦ rotateHeight m r s) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro s hs
    rw [mem_range] at hs ⊢
    unfold rotateHeight
    split <;> omega
  · intro s hs t ht he
    rw [mem_range] at hs ht
    unfold rotateHeight at he
    split_ifs at he <;> omega
  · intro t ht
    rw [mem_range] at ht
    by_cases h : r ≤ t
    · exact ⟨t - r, mem_range.mpr (by omega), by unfold rotateHeight; split <;> omega⟩
    · exact ⟨t + m - r, mem_range.mpr (by omega), by unfold rotateHeight; split <;> omega⟩

private theorem cyclic_defect {b : ℕ → ℝ} (hb : b m = 0)
    (hd : ∀ i j, i + j ≤ m → |b (i + j) - b i - b j| ≤ D) (hr : r ≤ m)
    (s : ℕ) (hs : s < m) :
    |b (rotateHeight m r s) - b r - b s| ≤ 2 * D := by
  unfold rotateHeight
  split
  next h =>
    have hD := (abs_nonneg _).trans (hd r s h.le)
    exact (hd r s h.le).trans (by linarith only [hD])
  next h =>
    have h₁ := abs_le.mp (hd (r + s - m) (m - s) (by omega))
    have h₂ := abs_le.mp (hd (m - s) s (by omega))
    rw [show r + s - m + (m - s) = r by omega] at h₁
    rw [Nat.sub_add_cancel hs.le, hb] at h₂
    rw [abs_le]
    constructor <;> linarith only [h₁, h₂]

/-- A defect of D on every admissible sum controls the error from the
endpoint slope by 2D, uniformly over all positive heights. -/
theorem displacement_stability (hm : 0 < m) (h₀ : k 0 = 0)
    (hd : ∀ i j, i + j ≤ m → |k (i + j) - k i - k j| ≤ D) (hr : r ≤ m) :
    |k r - k m / m * r| ≤ 2 * D := by
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hD : 0 ≤ D := (abs_nonneg _).trans (hd 0 0 (by omega))
  rcases Nat.eq_zero_or_pos r with h | _
  · simp [h, h₀, hD]
  let b := fun i : ℕ ↦ k i - k m / m * i
  have hb : b m = 0 := by simp [b, div_mul_cancel₀ _ hm'.ne']
  have hd' (i j : ℕ) (h : i + j ≤ m) : |b (i + j) - b i - b j| ≤ D := by
    have he : b (i + j) - b i - b j = k (i + j) - k i - k j := by
      simp only [b, Nat.cast_add]
      ring
    rw [he]
    exact hd i j h
  have hs : |∑ s ∈ range m, (b (rotateHeight m r s) - b r - b s)| ≤
      ∑ _ ∈ range m, 2 * D :=
    (abs_sum_le_sum_abs _ _).trans
      (sum_le_sum fun s h ↦ cyclic_defect hb hd' hr s (mem_range.mp h))
  simp only [sum_sub_distrib, sum_rotateHeight hr, sum_const, card_range, nsmul_eq_mul] at hs
  rw [sub_right_comm, sub_self, zero_sub, abs_neg, abs_mul, abs_of_pos hm'] at hs
  exact le_of_mul_le_mul_left hs hm'

/-- Extend k beyond m by concatenating the endpoint displacement with an
initial displacement. This is only used up to height 2m. -/
def extendDisplacement {α : Type*} [Add α] (k : ℕ → α) (m r : ℕ) : α :=
  if r ≤ m then k r else k m + k (r - m)

theorem extendDisplacement_of_le {α : Type*} [Add α] (k : ℕ → α) (hr : r ≤ m) :
    extendDisplacement k m r = k r := ite_eq_left hr

theorem extendDisplacement_of_lt {α : Type*} [Add α] (k : ℕ → α) (hr : m < r) :
    extendDisplacement k m r = k m + k (r - m) := ite_eq_right hr.not_ge

theorem displacement_stability_twice (hm : 0 < m) (h₀ : k 0 = 0)
    (hd : ∀ i j, i + j ≤ m → |k (i + j) - k i - k j| ≤ D) (hr : r ≤ 2 * m) :
    |extendDisplacement k m r - k m / m * r| ≤ 2 * D := by
  rcases le_or_gt r m with h | h
  · rw [extendDisplacement_of_le _ h]
    exact displacement_stability hm h₀ hd h
  have he := displacement_stability hm h₀ hd (show r - m ≤ m by omega)
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  rw [Nat.cast_sub h.le, mul_sub, div_mul_cancel₀ _ hm'.ne'] at he
  rw [extendDisplacement_of_lt _ h, show k m + k (r - m) - k m / m * r =
    k (r - m) - (k m / m * r - k m) by ring]
  exact he

end LPP.LowerTail

