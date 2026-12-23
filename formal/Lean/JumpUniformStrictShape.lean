import JumpUniformContactUniqueness
import JumpActualSlopeRepresentation

noncomputable section
open Classical MeasureTheory Set Filter Topology LPP.Shape LPP.Landscape LPP.Directional
namespace KpzJumpAudit.FiniteLPP

/-- The actual Uniform simplex derivative is strictly decreasing as
a consequence of unique contacts, not a curvature assumption. -/
theorem uniform_deriv_strictAnti :
    StrictAntiOn (deriv (simplex LPP.uniformWeights)) (Ioo (0:ℝ) 1) := by
  let μ := LPP.uniformWeights
  let hμ := LPP.uniform_conditionB
  intro x hx y hy hxy
  have hcontact (v : ℝ) (hv : v∈Ioo (0:ℝ) 1) :
      shapeDeficit μ (deriv (simplex μ) v) v=0 := by
    have H := (deriv_contact hμ hv ((simplex_regular hμ).1 _ hv)).2
    change simplex μ v-deriv (simplex μ) v*v=intercept (simplex μ) (deriv (simplex μ) v) at H
    unfold shapeDeficit
    linarith only [H]
  by_contra! H
  rcases H.eq_or_lt with he|he
  · obtain ⟨z,hz,hu⟩ := uniform_contact_unique (deriv (simplex μ) x)
    have hz₁ := hu x ⟨⟨hx.1.le,hx.2.le⟩,hcontact x hx⟩
    have hz₂ := hu y ⟨⟨hy.1.le,hy.2.le⟩,by rw [he];exact hcontact y hy⟩
    exact (ne_of_lt hxy) (hz₁.trans hz₂.symm)
  · have H' := actual_contact_order μ hμ _ _ y x he ⟨hy.1.le,hy.2.le⟩ ⟨hx.1.le,hx.2.le⟩
      (hcontact y hy) (hcontact x hx)
    exact (not_le_of_gt hxy) H'

/-- The actual inverse of the strictly decreasing derivative. Its
definition is unique at every finite slope, and it is an order
isomorphism into the order-dual interior interval. -/
def uniformSlopeIso : (Ioo (0:ℝ) 1) ≃o ℝᵒᵈ where
  toFun v := OrderDual.toDual (deriv (simplex LPP.uniformWeights) v.val)
  invFun d := ⟨Classical.choose (actual_slope_represented LPP.uniformWeights LPP.uniform_conditionB (OrderDual.ofDual d)),
    (Classical.choose_spec (actual_slope_represented LPP.uniformWeights LPP.uniform_conditionB (OrderDual.ofDual d))).1⟩
  left_inv v := by
    apply Subtype.ext
    let u := Classical.choose (actual_slope_represented LPP.uniformWeights LPP.uniform_conditionB (deriv (simplex LPP.uniformWeights) v.val))
    have hu := Classical.choose_spec (actual_slope_represented LPP.uniformWeights LPP.uniform_conditionB (deriv (simplex LPP.uniformWeights) v.val))
    change u=v.val
    exact uniform_deriv_strictAnti.injOn hu.1 v.property hu.2
  right_inv d := by
    change OrderDual.toDual (deriv (simplex LPP.uniformWeights)
      (Classical.choose (actual_slope_represented LPP.uniformWeights LPP.uniform_conditionB (OrderDual.ofDual d))))=d
    rw [(Classical.choose_spec (actual_slope_represented LPP.uniformWeights LPP.uniform_conditionB (OrderDual.ofDual d))).2]
    rfl
  map_rel_iff' := by
    intro u v
    change deriv (simplex LPP.uniformWeights) v.val≤deriv (simplex LPP.uniformWeights) u.val ↔ u.val≤v.val
    constructor
    · intro h
      by_contra! hh
      exact (not_le_of_gt (uniform_deriv_strictAnti v.property u.property hh)) h
    · exact uniform_deriv_strictAnti.antitoneOn u.property v.property

theorem uniform_contact_inverse_continuous : Continuous uniformSlopeIso.symm :=
  uniformSlopeIso.symm.continuous

#print axioms uniform_deriv_strictAnti
#print axioms uniformSlopeIso
#print axioms uniform_contact_inverse_continuous
end KpzJumpAudit.FiniteLPP
