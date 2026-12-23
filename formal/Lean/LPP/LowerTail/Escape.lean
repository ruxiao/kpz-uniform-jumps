module

public import LPP.LowerTail.EscapeCrossing
public import LPP.LowerTail.ScalesDistance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The displacement bound (3.8), pp. 38–39

Proved under (B). The threshold on the right is the least possible target
column, while on the left it is the greatest. The crossing comparison and
the deterministic cost bound apply separately to these two sets. The
estimate holds uniformly for every admissible label and every real scale
at least the cost scale.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real

namespace LPP.LowerTail
open Shape

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {m : ℤ} {p V z L η : ℝ}

private theorem solve_escape (hL : 0 < L) (hz : 0 < z) (hη : 0 < η)
    (h : η ^ 2 * L ≤ 48 * z * η + 128) :
    η ≤ 96 * (z / L + 1 / √L) := by
  have hs := sqrt_pos.mpr hL
  rcases le_or_gt (η * L) (96 * z) with h₁ | h₁
  · have h₂ := (le_div_iff₀ hL).mpr h₁
    rw [mul_div_assoc] at h₂
    linarith only [h₂, one_div_pos.mpr hs]
  have h₂ : η ^ 2 * L ≤ 256 := by
    linarith only [h, mul_lt_mul_of_pos_right h₁ hη]
  have h₃ : η * √L ≤ 16 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [mul_pow, sq_sqrt hL.le]
    exact h₂.trans_eq (by norm_num)
  have h₄ := (le_div_iff₀ hs).mpr h₃
  have he : (16 : ℝ) / √L = 16 * (1 / √L) := by rw [mul_one_div]
  rw [he] at h₄
  linarith only [h₄, div_pos hz hL, one_div_pos.mpr hs]

variable (hμ : ConditionB μ) (hp : (∫ x, x ∂μ) < p)

include hμ hp

/-- The one-sided estimate, for any set of target columns that share an
intervening far column. -/
theorem escape_one_side {hm : 0 < m} (hV : costScale μ p hm ≤ V) (hL : 1 ≤ L)
    (hz : 1 ≤ z) (S : Set ℕ)
    (hy : S.Nonempty → ∃ y : ℕ,
      L * widthAt μ p hm V ≤ |(y : ℝ) - firstMin μ p hm| ∧
      ∀ j ∈ S, (firstMin μ p hm ≤ y ∧ y ≤ j) ∨ (j ≤ y ∧ y ≤ firstMin μ p hm)) :
    (iid μ).real (reachesScore p (price μ p) hm S (-(z * V))) ≤
      96 * (z / L + 1 / √L) := by
  have hL' := zero_lt_one.trans_le hL
  have hz' := zero_lt_one.trans_le hz
  have hv := (costScale_pos hμ hp hm).trans_le hV
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp only [reachesScore, notMem_empty, false_and, exists_false, ofPred_false, measureReal_empty]
    positivity
  obtain ⟨y, hfar, hside⟩ := hy hS
  let η := (iid μ).real (reachesScore p (price μ p) hm S (-(z * V)))
  rcases (measureReal_nonneg (μ := iid μ)
    (s := reachesScore p (price μ p) hm S (-(z * V)))).eq_or_lt with he | hη
  · rw [← he]
    positivity
  have hl := endpointCost_far hμ hp hV hL hfar
  have hu := reach_to_cost hμ hp hV hz S hside hη le_rfl
  apply solve_escape hL' hz' hη
  apply le_of_mul_le_mul_right _ hv
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hl (sq_nonneg η)).trans hu

/-- Proposition 3.3, (3.8). The constant 192 is independent of the law,
label, height and the three real parameters `V`, `L`, `z`. -/
theorem escape_bound {hm : 0 < m} (hV : costScale μ p hm ≤ V) (hL : 1 ≤ L) (hz : 1 ≤ z) :
    (iid μ).real {ω | ∃ j : ℕ, L * widthAt μ p hm V ≤ |(j : ℝ) - firstMin μ p hm| ∧
        -(z * V) ≤ endpointValue ω p (price μ p) hm (Int.natCast_nonneg j)} ≤
      192 * (z / L + 1 / √L) := by
  let a := firstMin μ p hm
  let r := L * (widthAt μ p hm V : ℝ)
  let S := {j : ℕ | r ≤ (j : ℝ) - a}
  let T := {j : ℕ | r ≤ (a : ℝ) - j}
  have hr : 0 ≤ r := mul_nonneg (zero_le_one.trans hL) (Nat.cast_nonneg _)
  have hS (h : S.Nonempty) : ∃ y : ℕ, r ≤ |(y : ℝ) - a| ∧
      ∀ j ∈ S, (a ≤ y ∧ y ≤ j) ∨ (j ≤ y ∧ y ≤ a) := by
    have he : r ≤ ((sInf S : ℕ) : ℝ) - a := Nat.sInf_mem h
    refine ⟨sInf S, he.trans (le_abs_self _), fun j hj ↦ Or.inl ⟨?_, Nat.sInf_le hj⟩⟩
    exact Nat.cast_le.mp (sub_nonneg.mp (hr.trans he))
  have hT (h : T.Nonempty) : ∃ y : ℕ, r ≤ |(y : ℝ) - a| ∧
      ∀ j ∈ T, (a ≤ y ∧ y ≤ j) ∨ (j ≤ y ∧ y ≤ a) := by
    have hb : BddAbove T := ⟨a, fun j hj ↦ Nat.cast_le.mp
      (sub_nonneg.mp (hr.trans (show r ≤ (a : ℝ) - j from hj)))⟩
    have he : r ≤ (a : ℝ) - sSup T := Nat.sSup_mem h hb
    refine ⟨sSup T, by rw [abs_sub_comm]; exact he.trans (le_abs_self _),
      fun j hj ↦ Or.inr ⟨le_csSup hb hj, ?_⟩⟩
    exact Nat.cast_le.mp (sub_nonneg.mp (hr.trans he))
  have hs := escape_one_side hμ hp hV hL hz S hS
  have ht := escape_one_side hμ hp hV hL hz T hT
  let F (s : Set ℕ) := reachesScore p (price μ p) hm s (-(z * V))
  refine (measureReal_mono (s₂ := F S ∪ F T) ?_).trans
    ((measureReal_union_le _ _).trans ((add_le_add hs ht).trans_eq (by ring)))
  rintro ω ⟨j, hj, he⟩
  rcases le_abs.mp hj with hj | hj
  · exact Or.inl ⟨j, hj, he⟩
  · rw [neg_sub] at hj
    exact Or.inr ⟨j, hj, he⟩

end LPP.LowerTail
