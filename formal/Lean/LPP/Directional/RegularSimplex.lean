module

public import LPP.Directional.RegularDerivative
public import LPP.Shape.Duality
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The derivative of the shape on the unit simplex, p. 50 -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology

namespace LPP.Shape

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {v x : ℝ}
variable (hμ : ConditionB μ) (hsub : SublevelLower μ)

include hμ

theorem simplex_eq_crossSection (hv : v ∈ Ico (0 : ℝ) 1) :
    simplex μ v = (1 - v) * crossSection μ (v / (1 - v)) := by
  have h := sub_pos.mpr hv.2
  have he := realShape_smul hμ (1 - v) h.le (v / (1 - v), 1)
    ⟨div_nonneg hv.1 h.le, zero_le_one⟩
  simpa only [simplex, crossSection, Prod.smul_mk, smul_eq_mul,
    mul_div_cancel₀ _ h.ne', mul_one] using he

include hsub

/-- Differentiating the homogeneous change of coordinates gives the difference
of the two coefficients of the supporting plane. -/
theorem hasDerivAt_simplex (hv : v ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (simplex μ) (slope μ (deriv (crossSection μ) (v / (1 - v)))) v := by
  have ht := sub_pos.mpr hv.2
  have hx := div_pos hv.1 ht
  have hp := deriv_crossSection_supports hμ hsub hx
  have hr : HasDerivAt (fun w : ℝ => w / (1 - w)) (1 / (1 - v) ^ 2) v := by
    have h := (hasDerivAt_id' v).div ((hasDerivAt_id' v).const_sub 1) ht.ne'
    simpa only [Pi.div_def, one_mul, mul_neg_one, sub_neg_eq_add, sub_add_cancel] using h
  have hd := ((hasDerivAt_id' v).const_sub 1).mul
    ((differentiableAt_crossSection hμ hsub hx).hasDerivAt.comp v hr)
  have he : slope μ (deriv (crossSection μ) (v / (1 - v))) =
      -1 * crossSection μ (v / (1 - v)) + (1 - v) *
        (deriv (crossSection μ) (v / (1 - v)) * (1 / (1 - v) ^ 2)) := by
    rw [slope, price_at_contact (hp.contact hx.le)]
    field_simp
    ring
  rw [he]
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hv.1 hv.2] with w hw
  exact simplex_eq_crossSection hμ ⟨hw.1.le, hw.2⟩

theorem differentiableAt_simplex (hv : v ∈ Ioo (0 : ℝ) 1) :
    DifferentiableAt ℝ (simplex μ) v :=
  (hasDerivAt_simplex hμ hsub hv).differentiableAt

theorem deriv_simplex (hv : v ∈ Ioo (0 : ℝ) 1) :
    deriv (simplex μ) v = slope μ (deriv (crossSection μ) (v / (1 - v))) :=
  (hasDerivAt_simplex hμ hsub hv).deriv

/-- The derivative identity in the displacement-per-row coordinate. -/
theorem deriv_simplex_ratio (hx : 0 < x) :
    deriv (simplex μ) (x / (1 + x)) =
      deriv (crossSection μ) x - price μ (deriv (crossSection μ) x) := by
  have ht : 0 < 1 + x := by positivity
  have hv : x / (1 + x) ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos hx ht, (div_lt_one ht).mpr (by linarith only)⟩
  have he : x / (1 + x) / (1 - x / (1 + x)) = x := by
    rw [div_eq_iff (sub_pos.mpr hv.2).ne']
    field_simp
    ring
  rw [deriv_simplex hμ hsub hv, he, slope]

end LPP.Shape
