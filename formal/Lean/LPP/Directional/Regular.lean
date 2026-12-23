module

public import LPP.Directional.RegularSimplex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Local half-Hölder continuity of the derivative on the unit simplex, p. 50 -/

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace LPP.Shape

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {a b v w : ℝ}

private theorem ratio_mono (hvw : v ≤ w) (hw : w < 1) : v / (1 - v) ≤ w / (1 - w) := by
  rw [div_le_div_iff₀ (sub_pos.mpr (hvw.trans_lt hw)) (sub_pos.mpr hw)]
  linarith only [hvw]

private theorem sqrt_ratio_bound (hb : b < 1) (hv : v ≤ b) (hw : w ≤ b) :
    √|v / (1 - v) - w / (1 - w)| ≤ √|v - w| / (1 - b) := by
  have hv' := sub_pos.mpr (hv.trans_lt hb)
  have hw' := sub_pos.mpr (hw.trans_lt hb)
  have hb' := sub_pos.mpr hb
  have he : v / (1 - v) - w / (1 - w) = (v - w) / ((1 - v) * (1 - w)) := by
    field_simp
    ring
  have hm : (1 - b) ^ 2 ≤ (1 - v) * (1 - w) := by
    rw [sq]
    exact mul_le_mul (sub_le_sub_left hv _) (sub_le_sub_left hw _) hb'.le hv'.le
  rw [he, abs_div, abs_of_pos (mul_pos hv' hw')]
  have h := Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (abs_nonneg (v - w))
    (pow_pos hb' 2) hm)
  rwa [Real.sqrt_div (abs_nonneg (v - w)) ((1 - b) ^ 2), Real.sqrt_sq hb'.le] at h

/-- Uniform half-Hölder bound for the derivative of the simplex section on
every compact subinterval of the open unit interval. -/
theorem deriv_simplex_holder (hμ : ConditionB μ) (hsub : SublevelLower μ)
    (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ v ∈ Icc a b, ∀ w ∈ Icc a b,
      |deriv (simplex μ) v - deriv (simplex μ) w| ≤ K * √|v - w| := by
  have ha' := div_pos ha (sub_pos.mpr (hab.trans_lt hb))
  have hab' := ratio_mono hab hb
  obtain ⟨K, hK, hd⟩ := deriv_crossSection_holder hμ hsub ha' hab'
  obtain ⟨p₀, _, hp₀, _, hrange⟩ := compact_support_range hμ ha' hab'
  obtain ⟨L, hL⟩ := price_lipschitz_Ici hμ hp₀
  have hm {v : ℝ} (hv : v ∈ Icc a b) :
      v / (1 - v) ∈ Icc (a / (1 - a)) (b / (1 - b)) :=
    ⟨ratio_mono hv.1 (hv.2.trans_lt hb), ratio_mono hv.2 hb⟩
  have hp {v : ℝ} (hv : v ∈ Icc a b) :
      deriv (crossSection μ) (v / (1 - v)) ∈ Ici p₀ :=
    (hrange (hm hv) (deriv_crossSection_supports hμ hsub (ha'.trans_le (hm hv).1))).1
  have hb' := sub_pos.mpr hb
  refine ⟨(1 + (L : ℝ)) * K / (1 - b), by positivity, ?_⟩
  intro v hv w hw
  rw [deriv_simplex hμ hsub ⟨ha.trans_le hv.1, hv.2.trans_lt hb⟩,
    deriv_simplex hμ hsub ⟨ha.trans_le hw.1, hw.2.trans_lt hb⟩, slope, slope,
    sub_sub_sub_comm]
  have hq := hL.dist_le_mul _ (hp hv) _ (hp hw)
  rw [Real.dist_eq, Real.dist_eq] at hq
  refine (abs_sub _ _).trans ((add_le_add le_rfl hq).trans ?_)
  rw [← one_add_mul]
  refine (mul_le_mul_of_nonneg_left ((hd _ (hm hv) _ (hm hw)).trans
    (mul_le_mul_of_nonneg_left (sqrt_ratio_bound hb hv.2 hw.2) hK.le))
    (by positivity : 0 ≤ 1 + (L : ℝ))).trans_eq ?_
  ring

end LPP.Shape
