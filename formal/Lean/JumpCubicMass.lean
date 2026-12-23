import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

noncomputable section
open scoped BigOperators
namespace KpzJumpAudit

/-- Linear raw deficit on a chosen path forces linear cubic deficit.
No independence of the path is required. -/
theorem cubic_mass_lower {ι : Type*} (S : Finset ι) (x : ι → ℝ) (a : ℝ)
    (ha : 0 ≤ a) (hx : ∀ i ∈ S, 0 ≤ x i)
    (hm : a * S.card ≤ ∑ i ∈ S, x i) :
    a^3 * S.card ≤ ∑ i ∈ S, (x i)^3 := by
  have hpoint (i : ι) (hi : i ∈ S) : 3*a^2*x i - 2*a^3 ≤ (x i)^3 := by
    have h := mul_nonneg (sq_nonneg (x i-a)) (show 0 ≤ x i+2*a by linarith [hx i hi])
    nlinarith only [h]
  have h := Finset.sum_le_sum hpoint
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at h
  have hh := mul_le_mul_of_nonneg_left hm (show 0≤3*a^2 by positivity)
  nlinarith only [h, hh]

#print axioms cubic_mass_lower
end KpzJumpAudit
