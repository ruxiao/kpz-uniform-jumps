module

public import LPP.LowerTail.Prekopa
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# The left tail of a variable with log-concave CDF

Proved. In Lemma 3.2, p. 38, the secant from `a` to `b` bounds the
CDF to the left of `a`. We retain the factor `P(X ≤ a)` when integrating
the bound to estimate the mean overshoot.
-/

@[expose] public section

open MeasureTheory

namespace LPP.LowerTail

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : Ω → ℝ} {a b δ : ℝ}

private theorem log_gap {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (hv' : v ≤ 1)
    (huv : u ≤ v) : v - u ≤ Real.log v - Real.log u := by
  have h := Real.log_le_sub_one_of_pos (div_pos hu hv)
  rw [Real.log_div hu.ne' hv.ne'] at h
  have h' : v - u ≤ 1 - u / v := by
    rw [le_sub_comm, div_le_iff₀ hv]
    nlinarith [mul_nonneg (sub_nonneg.mpr huv) (sub_nonneg.mpr hv')]
  linarith

/-- Proved. The probability increment over an interval gives a lower bound
on the increment of the log CDF. This formulation allows vanishing CDFs. -/
theorem CDFLogConcave.secant (hc : CDFLogConcave μ X)
    (hab : a < b) (hgap : δ ≤ μ.real {ω | X ω ≤ b} - μ.real {ω | X ω ≤ a})
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | X ω ≤ a - t} ≤
      μ.real {ω | X ω ≤ a} * Real.exp (-(δ / (b - a)) * t) := by
  let F (r : ℝ) := μ.real {ω | X ω ≤ r}
  have hm : Monotone F := fun _ _ hrs => measureReal_mono fun _ h => le_trans h hrs
  change F (a - t) ≤ F a * _
  rcases le_or_gt (F (a - t)) 0 with hz | hp
  · exact hz.trans (mul_nonneg measureReal_nonneg (Real.exp_pos _).le)
  have ha := hp.trans_le (hm (sub_le_self a ht))
  have hb := ha.trans_le (hm hab.le)
  have hd := sub_pos.mpr hab
  have hd' := add_pos_of_pos_of_nonneg hd ht
  let u := (b - a) / (b - a + t)
  have he : u * (a - t) + (1 - u) * b = a := by
    dsimp [u]
    field_simp
    ring
  have h₁ : F (a - t) ^ u * F b ^ (1 - u) ≤ F a := by
    have h := hc (a - t) b u (div_nonneg hd.le hd'.le)
      ((div_le_one hd').mpr (le_add_of_nonneg_right ht))
    rw [he] at h
    exact h
  have h₂ := Real.log_le_log
    (mul_pos (Real.rpow_pos_of_pos hp u) (Real.rpow_pos_of_pos hb (1 - u))) h₁
  rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow hp, Real.log_rpow hb] at h₂
  have h₃ := hgap.trans (log_gap ha hb measureReal_le_one (hm hab.le))
  rw [← Real.log_le_log_iff hp (by positivity), Real.log_mul ha.ne' (Real.exp_pos _).ne',
    Real.log_exp]
  dsimp only [u] at h₂
  field_simp at h₂ ⊢
  linarith only [h₂, mul_le_mul_of_nonneg_right h₃ ht]

/-- Proved. The mean excess below the left endpoint is bounded by the CDF
there times the reciprocal secant slope. -/
theorem CDFLogConcave.overshoot (hc : CDFLogConcave μ X) (hi : Integrable X μ)
    (hab : a < b) (hδ : 0 < δ)
    (hgap : δ ≤ μ.real {ω | X ω ≤ b} - μ.real {ω | X ω ≤ a}) :
    (∫ ω, max (a - X ω) 0 ∂μ) ≤ μ.real {ω | X ω ≤ a} * ((b - a) / δ) := by
  have hY : Integrable (fun ω => max (a - X ω) 0) μ :=
    ((integrable_const a).sub hi).sup (integrable_const _)
  rw [hY.integral_eq_integral_meas_lt (.of_forall fun _ => le_max_right _ _)]
  have hs := neg_neg_of_pos (div_pos hδ (sub_pos.mpr hab))
  calc
    _ ≤ ∫ t in Set.Ioi (0 : ℝ), μ.real {ω | X ω ≤ a} *
          Real.exp (-(δ / (b - a)) * t) := by
      apply integral_mono_of_nonneg (.of_forall fun _ => measureReal_nonneg)
        ((integrableOn_exp_mul_Ioi hs 0).const_mul _)
      apply (ae_restrict_iff' measurableSet_Ioi).mpr
      refine .of_forall fun t (ht : 0 < t) => ?_
      refine le_trans (measureReal_mono ?_) (hc.secant hab hgap ht.le)
      intro ω h
      change t < max (a - X ω) 0 at h
      have := (lt_max_iff.mp h).resolve_right ht.not_gt
      change X ω ≤ a - t
      linarith
    _ = _ := by
      rw [integral_const_mul, integral_exp_mul_Ioi hs, mul_zero, Real.exp_zero]
      field_simp

end LPP.LowerTail
