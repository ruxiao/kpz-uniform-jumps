import JumpUniformStrictShape
import Mathlib.Analysis.Calculus.Deriv.Slope

noncomputable section
open Classical MeasureTheory Set Filter Topology LPP.Shape LPP.Landscape LPP.Directional
namespace KpzJumpAudit.FiniteLPP

def uniformContact (d : ℝ) : ℝ := (uniformSlopeIso.symm (OrderDual.toDual d)).val

theorem uniformContact_continuous : Continuous uniformContact :=
  continuous_subtype_val.comp (uniform_contact_inverse_continuous.comp continuous_id)

theorem uniformContact_spec (d : ℝ) :
    uniformContact d ∈ Icc (0:ℝ) 1 ∧
      shapeDeficit LPP.uniformWeights d (uniformContact d)=0 := by
  have hv := (uniformSlopeIso.symm (OrderDual.toDual d)).property
  have hd : deriv (simplex LPP.uniformWeights) (uniformContact d)=d :=
    uniformSlopeIso.apply_symm_apply (OrderDual.toDual d)
  have H := (deriv_contact LPP.uniform_conditionB hv ((simplex_regular LPP.uniform_conditionB).1 _ hv)).2
  change simplex LPP.uniformWeights (uniformContact d) -
    deriv (simplex LPP.uniformWeights) (uniformContact d)*uniformContact d =
    intercept (simplex LPP.uniformWeights) (deriv (simplex LPP.uniformWeights) (uniformContact d)) at H
  rw [hd] at H
  refine ⟨⟨hv.1.le,hv.2.le⟩,?_⟩
  unfold shapeDeficit
  linarith only [H]

set_option maxHeartbeats 2000000 in
theorem uniform_intercept_hasDerivAt (d : ℝ) :
    HasDerivAt (intercept (simplex LPP.uniformWeights)) (-uniformContact d) d := by
  let b := intercept (simplex LPP.uniformWeights)
  let v := uniformContact
  have H (e : ℝ) : -(e-d)*v d ≤ b e-b d ∧ b e-b d ≤ -(e-d)*v e := by
    have H₁ := deficit_nonnegative LPP.uniformWeights LPP.uniform_conditionB e (v d) (uniformContact_spec d).1
    have H₂ := deficit_nonnegative LPP.uniformWeights LPP.uniform_conditionB d (v e) (uniformContact_spec e).1
    have E₁ := (uniformContact_spec d).2
    have E₂ := (uniformContact_spec e).2
    unfold shapeDeficit at H₁ H₂ E₁ E₂
    change b e+e*v d-simplex LPP.uniformWeights (v d) ≥ 0 at H₁
    change b d+d*v e-simplex LPP.uniformWeights (v e) ≥ 0 at H₂
    change b d+d*v d-simplex LPP.uniformWeights (v d)=0 at E₁
    change b e+e*v e-simplex LPP.uniformWeights (v e)=0 at E₂
    constructor <;> linarith only [H₁,H₂,E₁,E₂]
  rw [hasDerivAt_iff_tendsto_slope]
  change Tendsto (slope b d) (𝓝[≠] d) (𝓝 (-v d))
  have hv : Tendsto (fun e=> -v e) (𝓝[≠] d) (𝓝 (-v d)) :=
    (uniformContact_continuous.neg.continuousAt).continuousWithinAt
  have hc : Tendsto (fun _ : ℝ=> -v d) (𝓝[≠] d) (𝓝 (-v d)) := tendsto_const_nhds
  have hmin : Tendsto (fun e=> min (-v d) (-v e)) (𝓝[≠] d) (𝓝 (-v d)) := by simpa only [min_self] using hc.min hv
  have hmax : Tendsto (fun e=> max (-v d) (-v e)) (𝓝[≠] d) (𝓝 (-v d)) := by simpa only [max_self] using hc.max hv
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hmin hmax
  · filter_upwards [self_mem_nhdsWithin] with e he
    have hn : e≠d := he
    rw [slope_def_field]
    rcases lt_or_gt_of_ne hn with h|h
    · apply (le_div_iff_of_neg (sub_neg.mpr h)).2
      have hm := min_le_right (-v d) (-v e)
      have hh := mul_le_mul_of_nonpos_right hm (sub_neg.mpr h).le
      nlinarith only [hh,(H e).2]
    · apply (le_div_iff₀ (sub_pos.mpr h)).2
      have hm := min_le_left (-v d) (-v e)
      have hh := mul_le_mul_of_nonneg_right hm (sub_pos.mpr h).le
      nlinarith only [hh,(H e).1]
  · filter_upwards [self_mem_nhdsWithin] with e he
    have hn : e≠d := he
    rw [slope_def_field]
    rcases lt_or_gt_of_ne hn with h|h
    · apply (div_le_iff_of_neg (sub_neg.mpr h)).2
      have hm := le_max_left (-v d) (-v e)
      have hh := mul_le_mul_of_nonpos_right hm (sub_neg.mpr h).le
      nlinarith only [hh,(H e).1]
    · apply (div_le_iff₀ (sub_pos.mpr h)).2
      have hm := le_max_right (-v d) (-v e)
      have hh := mul_le_mul_of_nonneg_right hm (sub_pos.mpr h).le
      nlinarith only [hh,(H e).2]

#print axioms uniformContact_continuous
#print axioms uniformContact_spec
#print axioms uniform_intercept_hasDerivAt
end KpzJumpAudit.FiniteLPP
