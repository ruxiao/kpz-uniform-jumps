module

public import LPP.LowerTail.OuterLoss

/-!
# Deterministic choice of the preceding displacements in (3.18), pp. 43–44

After i slabs the prescribed starting column is i times the left endpoint
plus the smaller of the selected offset and i times the width. This rule
depends only on the selected offset. Each step has a loss bound uniform
in the index of the slab and the offset.
-/

@[expose] public section
noncomputable section
open MeasureTheory

namespace LPP.LowerTail
open Shape

def bandColumn (l w d i : ℕ) : ℕ := i * l + min (i * w) d

@[simp] theorem bandColumn_zero (l w d : ℕ) : bandColumn l w d 0 = 0 := by
  simp [bandColumn]

theorem bandColumn_last (l : ℕ) {w d K j : ℕ} (hK : K ≤ j) (hd : d ≤ K * w) :
    bandColumn l w d j = j * l + d := by
  unfold bandColumn
  rw [min_eq_right (hd.trans (Nat.mul_le_mul_right _ hK))]

theorem bandColumn_step (l w d i : ℕ) :
    bandColumn l w d i + l ≤ bandColumn l w d (i + 1) ∧
    bandColumn l w d (i + 1) ≤ bandColumn l w d i + (l + w) := by
  simp only [bandColumn, Nat.succ_mul]
  omega

theorem bandColumn_sum (l : ℕ) {w d K j : ℕ} (hK : K ≤ j) (hd : d ≤ K * w) :
    ∑ i ∈ Finset.range j, (bandColumn l w d (i + 1) - bandColumn l w d i) =
      j * l + d := by
  suffices ∀ n : ℕ, ∑ i ∈ Finset.range n, (bandColumn l w d (i + 1) - bandColumn l w d i) =
      bandColumn l w d n from (this j).trans (bandColumn_last l hK hd)
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have h := bandColumn_step l w d n
    omega

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {m : ℤ} {p p₁ A : ℝ}

/-- Loss of the deterministic piece in slab i from the prescribed column
to the next one. The offset d is fixed throughout the expectation. -/
theorem bandColumn_loss (hμ : ConditionB μ) (hp : (∫ t, t ∂μ) < p)
    {hm : 0 < m} (hA : costScale μ p hm ≤ A) (hp₁ : p ≤ p₁) (d i : ℕ) :
    let j := bandColumn (bandLeft μ p hm A) (widthAt μ p hm A) d
    ∃ h : (((j i : ℤ), i * m) : Site) ≤ ((j (i + 1) : ℤ), ((i : ℤ) + 1) * m - 1),
      (∫ ω, (rowValue ω p (price μ p) h)⁻ ∂iid μ) ≤ (3 + p₁ / weightSpread μ) * A := by
  let j := bandColumn (bandLeft μ p hm A) (widthAt μ p hm A) d
  have hs : j i + bandLeft μ p hm A ≤ j (i + 1) ∧
      j (i + 1) ≤ j i + (bandLeft μ p hm A + widthAt μ p hm A) := bandColumn_step ..
  have h : (((j i : ℤ), i * m) : Site) ≤ ((j (i + 1) : ℤ), ((i : ℤ) + 1) * m - 1) :=
    ⟨by dsimp; omega, by dsimp; rw [add_mul, one_mul]; omega⟩
  refine ⟨h, ?_⟩
  rw [rowValue_loss_translate hμ p _ hm h (by dsimp; rw [add_mul, one_mul])
    (i := j (i + 1) - j i) (by dsimp; omega)]
  exact endpoint_loss_bandLeft hμ hp hA hp₁ (by omega) (by omega)

end LPP.LowerTail

