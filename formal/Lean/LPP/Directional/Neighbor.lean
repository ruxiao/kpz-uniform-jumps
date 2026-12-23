module

public import LPP.Directional.BracketFilter
public import LPP.Directional.Entrance
public import LPP.Directional.Squeeze
import Mathlib.Tactic.Linarith

/-! # Adjacent labels and means of the two edge increments on p. 51 -/

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace LPP.Directional
open Stationary Shape

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : ℝ}

/-- Both mean bracket lengths can be made arbitrarily small with the same
pair of adjacent labels. -/
theorem neighbors (hμ : ConditionB μ) (hp : (∫ t, t ∂μ) < p)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ a b : ℝ, (∫ t, t ∂μ) < a ∧ a < p ∧ p < b ∧ b - a < δ ∧
      price μ a - price μ b < δ := by
  obtain ⟨u,hu,hup⟩ := exists_between hp
  obtain ⟨K,hK⟩ := price_lipschitz_Ici hμ hu
  have hk : 0 ≤ (K:ℝ) := K.coe_nonneg
  obtain ⟨r,hr,hr'⟩ := exists_between (lt_min (sub_pos.mpr hup)
    (show 0 < δ / (2*((K:ℝ)+1)) by positivity))
  have ha : u < p-r := by linarith only [hr'.trans_le (min_le_left ..)]
  have hb : u < p+r := by linarith only [hup,hr]
  have ht := (lt_div_iff₀ (by positivity : (0:ℝ) < 2*((K:ℝ)+1))).mp
    (hr'.trans_le (min_le_right ..))
  have hd := hK.dist_le_mul (p-r) ha.le (p+r) hb.le
  rw [Real.dist_eq, Real.dist_eq, abs_of_neg (by linarith only [hr] : p-r-(p+r)<0)] at hd
  refine ⟨p-r,p+r,hu.trans ha,sub_lt_self _ hr,lt_add_of_pos_right _ hr,?_,?_⟩
  · linarith only [ht, mul_nonneg hr.le hk]
  · linarith only [ht, hr, (le_abs_self _).trans hd]

/-- The realization for an endpoint of either bracket. -/
theorem edge_law (hμ : ConditionB μ) (hp : (∫ t, t ∂μ) < p) (x : Site) :
    ∃ ν : ProbabilityMeasure State,
      MeasurePreserving weights (ν : Measure State) (iid μ) ∧
      (∀ᵐ s ∂(ν : Measure State), DirectedState μ p s) ∧
      Integrable (fun s => increment s x (east x)) (ν : Measure State) ∧
      Integrable (fun s => increment s x (north x)) (ν : Measure State) ∧
      (∫ s, increment s x (east x) ∂(ν : Measure State)) = p ∧
      (∫ s, increment s x (north x) ∂(ν : Measure State)) = price μ p := by
  obtain ⟨ν,hν,_,hi,he,hd⟩ := stationary_increments hμ hp
  refine ⟨ν,hν.weights_preserving rfl,hν.localRule.and hd,
    integrable_increment hi _ _,integrable_increment hi _ _,?_,?_⟩
  · simpa [east] using he x (east x)
  · simpa [north] using he x (north x)

end LPP.Directional
