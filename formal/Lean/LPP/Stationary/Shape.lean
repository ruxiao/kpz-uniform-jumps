module

public import LPP.Stationary.Directions
public import LPP.Stationary.Recovery
public import LPP.Shape.Concentration
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# The random supporting functional on integer directions (p. 35)

The common almost sure event is over the joint law. Integrability is used to
control an increment whose base point itself depends on the dilation factor.
Neither an ergodicity assumption nor independence of heights and weights is used.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology

namespace LPP.Stationary

variable {π : ProbabilityMeasure Environment} {ν : ProbabilityMeasure State}

/-- Move the base point by n • u. Invariance makes the L¹ error exactly the
same as at zero, even though the translated samples vary with n. -/
theorem RecoveringLaw.moving_base (h : RecoveringLaw π ν)
    (hint : ∀ v, Integrable (fromZero v) (ν : Measure State)) (u v : Site) :
    TendstoInMeasure (ν : Measure State)
      (fun (n : ℕ) s => increment s (n • u) (n • (u + v)) / n) atTop (slope ν v) := by
  apply tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero
  apply (h.direction_l1 v (hint v)).congr
  intro n
  let f (s : State) := increment s 0 (n • v) / n - slope ν v s
  have hi : Integrable (slope ν v) (ν : Measure State) := integrable_condExp
  have hf : AEStronglyMeasurable f (ν : Measure State) :=
    (((hint (n • v)).div_const (n : ℝ)).sub hi).aestronglyMeasurable
  change eLpNorm f 1 (ν : Measure State) = _
  rw [← eLpNorm_comp_measurePreserving hf (h.preserving (n • u))]
  apply eLpNorm_congr_ae
  filter_upwards [h.slope_invariant hint v (n • u)] with s hs
  simp only [Function.comp_apply, f, shift_increment, zero_add, Pi.sub_apply, hs,
    smul_add, add_comm (n • v)]

theorem RecoveringLaw.slope_add (h : RecoveringLaw π ν)
    (hint : ∀ v, Integrable (fromZero v) (ν : Measure State)) :
    ∀ᵐ s ∂(ν : Measure State), ∀ u v : Site,
      slope ν (u + v) s = slope ν u s + slope ν v s := by
  refine ae_all_iff.mpr fun u => ae_all_iff.mpr fun v => ?_
  obtain ⟨k, hk, hsub⟩ := (h.moving_base hint u v).exists_seq_tendsto_ae
  filter_upwards [h.directions hint, hsub] with s hs hs'
  have h0 (w : Site) : Tendsto (fun n => increment s 0 (k n • w) / k n) atTop
      (𝓝 (slope ν w s)) := by
    simpa only [Function.comp_def, add_zero] using (hs w 0).comp hk.tendsto_atTop
  apply tendsto_nhds_unique (h0 (u + v))
  exact ((h0 u).add hs').congr fun n => by
    rw [← add_div, increment_add]

theorem RecoveringLaw.slope_linear (h : RecoveringLaw π ν)
    (hint : ∀ v, Integrable (fromZero v) (ν : Measure State)) :
    ∀ᵐ s ∂(ν : Measure State), ∀ u : Site,
      slope ν u s = u.1 * slope ν (1,0) s + u.2 * slope ν (0,1) s := by
  filter_upwards [h.slope_add hint] with s hs
  let F : Site →+ ℝ := {
    toFun := fun u => slope ν u s
    map_add' := hs
    map_zero' := by
      have hz := hs 0 0
      rw [add_zero] at hz
      exact (add_left_cancel (show slope ν 0 s + slope ν 0 s = slope ν 0 s + 0 by
        rw [add_zero]; exact hz.symm)) }
  intro u
  have he : u = u.1 • ((1,0) : Site) + u.2 • ((0,1) : Site) := by
    ext <;> simp
  change F u = _
  conv_lhs => rw [he, map_add, map_zsmul, map_zsmul, zsmul_eq_mul, zsmul_eq_mul]
  rfl

theorem RecoveringLaw.shape_le_slope {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h : RecoveringLaw π ν) (hμ : ConditionB μ) (hm : (π : Measure Environment) = iid μ)
    (hint : ∀ v, Integrable (fromZero v) (ν : Measure State)) :
    ∀ᵐ s ∂(ν : Measure State), ∀ u : Site, ∀ hu : 0 ≤ u, Shape.g μ hu ≤ slope ν u s := by
  have hp : MeasurePreserving weights (ν : Measure State) (iid μ) :=
    ⟨continuous_weights.measurable, (congrArg ProbabilityMeasure.toMeasure h.marginal).trans hm⟩
  have hr := hp.quasiMeasurePreserving.ae (Shape.rayLimits_of_conditionB hμ)
  filter_upwards [h.directions hint, h.dominates, hr] with s hs hd ht
  intro u hu
  refine le_of_tendsto_of_tendsto' (ht 0 u hu) (hs u 0) fun n => ?_
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  unfold Shape.score
  rw [add_comm (n • u) (0 : Site)]
  exact hd _ _ _

end LPP.Stationary
