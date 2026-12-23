module

public import LPP.LowerTail.MarkSum
public import LPP.LowerTail.Stein
import Mathlib.Tactic.Linarith

/-! # Cauchy–Schwarz estimate for the marked sum, p. 40 -/

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace LPP.LowerTail

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p q : ℝ} {m : ℤ}

theorem markSum_abs_mean (hμ : ConditionB μ) (p q : ℝ) (hm : 0 < m) (E : Finset ℤ) :
    (∫ ω, |markSum μ p q m E ω| ∂iid μ) ≤ Real.sqrt (m * (E.card : ℝ)) := by
  let Z := markSum μ p q m E
  let u := ∫ ω, |Z ω| ∂iid μ
  have hi := (integrable_markSum hμ p q m E).abs
  have hs := (markSum_square hμ p q m E).1
  have hd : (∫ ω, 2 * u * |Z ω| ∂iid μ) ≤ ∫ ω, Z ω ^ 2 + u ^ 2 ∂iid μ := by
    refine integral_mono (hi.const_mul _) (hs.add (integrable_const _)) ?_
    intro ω
    change 2 * u * |Z ω| ≤ Z ω ^ 2 + u ^ 2
    linarith only [sq_nonneg (|Z ω| - u), sq_abs (Z ω)]
  rw [integral_const_mul, integral_add hs (integrable_const _), integral_const,
    probReal_univ, one_smul] at hd
  change 2 * u * u ≤ (∫ ω, Z ω ^ 2 ∂iid μ) + u ^ 2 at hd
  change u ≤ _
  apply Real.le_sqrt_of_sq_le
  refine le_trans ?_ (markSum_second_moment hμ p q hm E)
  change u ^ 2 ≤ ∫ ω, Z ω ^ 2 ∂iid μ
  linarith only [hd]

theorem clipped_markSum_le (hμ : ConditionB μ) (p q : ℝ) (hm : 0 < m) (E : Finset ℤ)
    {a b : ℝ} (hab : a ≤ b) :
    (∫ ω, steinClip a b (freeScore p q hm ω) * markSum μ p q m E ω ∂iid μ) ≤
      (b-a) * Real.sqrt (m * (E.card : ℝ)) := by
  have hnn : 0 ≤ b-a := sub_nonneg.mpr hab
  have hi := (integrable_markSum hμ p q m E).abs.const_mul (b-a)
  have hs := (lipschitzWith_steinClip a b).continuous.measurable.comp
    (measurable_freeScore p q hm)
  have hz : Measurable (markSum μ p q m E) :=
    Finset.measurable_fun_sum _ (fun v _ => measurable_marked hμ p q m E v)
  have hle (ω : Site → ℝ) :
      |steinClip a b (freeScore p q hm ω) * markSum μ p q m E ω| ≤
        (b-a) * |markSum μ p q m E ω| := by
    rw [abs_mul, abs_of_nonneg (steinClip_nonneg ..)]
    exact mul_le_mul_of_nonneg_right
      ((steinClip_le ..).trans_eq (max_eq_left hnn)) (abs_nonneg _)
  have hg := hi.mono' (hs.mul hz).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => (Real.norm_eq_abs _).trans_le (hle ω))
  have h := integral_mono hg hi (fun ω => (le_abs_self _).trans (hle ω))
  rw [integral_const_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_left (markSum_abs_mean hμ p q hm E) hnn)

end LPP.LowerTail
