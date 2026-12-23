module

public import LPP.LowerTail.ScalesWidth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Growth of the cost outside its sublevel interval

Proved. This is the deterministic part of the argument for (3.8) on
p. 39. A point one width away from the first minimizer has cost above
`2 V`. The secant inequality propagates this gain to larger distances.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace LPP.LowerTail

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p V L : ℝ} {m : ℤ} {i j : ℕ}
variable (hμ : ConditionB μ) (hp : (∫ x, x ∂μ) < p)

include hμ hp

theorem costBand_diameter {hm : 0 < m} (hV : costScale μ p hm ≤ V)
    (hi : i ∈ costBand μ p hm V) (hj : j ∈ costBand μ p hm V) :
    i < j + widthAt μ p hm V := by
  obtain ⟨a, b, hab, he, hw⟩ := costBand_interval hμ hp hV
  rw [he, mem_Icc] at hi hj
  omega

theorem endpointCost_far {hm : 0 < m} (hV : costScale μ p hm ≤ V) (hL : 1 ≤ L)
    (hj : L * widthAt μ p hm V ≤ |(j : ℝ) - firstMin μ p hm|) :
    L * V ≤ endpointCost μ p hm j := by
  let w := widthAt μ p hm V
  let a := firstMin μ p hm
  have hw : 0 < (w : ℝ) := Nat.cast_pos.mpr (widthAt_pos hμ hp hV)
  have hw' : (w : ℝ) ≤ L * w := le_mul_of_one_le_left hw.le hL
  have ha : a ∈ costBand μ p hm V := firstMin_mem hμ hp hV
  have h₀ : 0 ≤ endpointCost μ p hm a := endpointCost_nonneg hμ hp hm _
  have he : endpointCost μ p hm a ≤ V :=
    (firstMin_spec hμ hp hm).trans_le ((minCost_le_scale hμ hp hm).trans hV)
  have hv := (costScale_pos hμ hp hm).le.trans hV
  change L * (w : ℝ) ≤ |(j : ℝ) - a| at hj
  apply le_of_mul_le_mul_left _ hw
  rcases le_total a j with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))] at hj
    have hwj : a + w ≤ j := by
      have h' : (a : ℝ) + w ≤ j := by linarith only [hj, hw']
      exact_mod_cast h'
    have hhigh : 2 * V < endpointCost μ p hm (a + w) :=
      lt_of_not_ge fun h' ↦ lt_irrefl (a + w) (costBand_diameter hμ hp hV (i := a + w) h' ha)
    have hs := endpointCost_secant hμ p hm (Nat.le_add_right a w) hwj
    rw [Nat.cast_add] at hs
    have h₁ := mul_le_mul hj (show V ≤ endpointCost μ p hm (a + w) -
      endpointCost μ p hm a by linarith only [he, hhigh]) hv (sub_nonneg.mpr (Nat.cast_le.mpr h))
    linarith only [hs, h₁, mul_nonneg hw.le h₀]
  · rw [abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr h)), neg_sub] at hj
    have hwj : j + w ≤ a := by
      have h' : (j : ℝ) + w ≤ a := by linarith only [hj, hw']
      exact_mod_cast h'
    have hhigh : 2 * V < endpointCost μ p hm (a - w) := by
      apply lt_of_not_ge
      intro hh
      have h' : a < a - w + w := costBand_diameter hμ hp hV ha (j := a - w) hh
      omega
    have hs := endpointCost_secant hμ p hm (show j ≤ a - w by omega) (Nat.sub_le a w)
    rw [Nat.cast_sub (by omega : w ≤ a)] at hs
    have h₁ := mul_le_mul hj (show V ≤ endpointCost μ p hm (a - w) -
      endpointCost μ p hm a by linarith only [he, hhigh]) hv (sub_nonneg.mpr (Nat.cast_le.mpr h))
    linarith only [hs, h₁, mul_nonneg hw.le h₀]

end LPP.LowerTail
