module

public import LPP.Profile.Independence
public import LPP.Profile.Mean
public import LPP.Profile.Stationary

/-!
# Independent sampling for the stationary profile, p. 52

The input, a fresh weight row and all subsequent rows have a product law.
One ordinary update of the independent input, followed by pinning, reproduces
the law of the input.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set ProbabilityTheory

namespace LPP.Profile
open Stationary

def pinnedLaw (ν : ProbabilityMeasure State) : Measure Row := (ν : Measure State).map (H 0)

instance (ν : ProbabilityMeasure State) : IsProbabilityMeasure (pinnedLaw ν) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_H 0).aemeasurable).mpr inferInstance

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {ν : ProbabilityMeasure State}
  {π : ProbabilityMeasure Environment} {v : ℝ} {t u : ℤ}

theorem pinned_preserving (hν : RecoveringLaw π ν) (t : ℤ) :
    MeasurePreserving (pinned t) (ν : Measure State) (pinnedLaw ν) :=
  ⟨measurable_pinned t, (identDistrib_pinned hν t).map_eq⟩

private theorem prod_preserving {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    {X : State → E} {Y : State → F} {P : Measure E} {Q : Measure F}
    (hX : MeasurePreserving X (ν : Measure State) P)
    (hY : MeasurePreserving Y (ν : Measure State) Q)
    (h : IndepFun X Y (ν : Measure State)) :
    MeasurePreserving (fun s => (X s, Y s)) (ν : Measure State) (P.prod Q) := by
  refine ⟨hX.measurable.prodMk hY.measurable, ?_⟩
  rw [h.map_prod_eq_prod_map_map hX.measurable.aemeasurable hY.measurable.aemeasurable,
    hX.map_eq, hY.map_eq]

variable (hν : RecoveringLaw (iidLaw μ) ν)
include hν

theorem indep_W_future (u : ℤ) :
    IndepFun (W u) (future u) (ν : Measure State) := by
  apply indep_future_of_measurable_past hν
  let _ : MeasurableSpace State := pastSigma u
  exact Measurable.of_eval fun i => measurable_past_weight u (layer_neg_site i u).ge

theorem W_future_preserving (u : ℤ) :
    MeasurePreserving (fun s => (W u s, future u s)) (ν : Measure State)
      ((rowLaw μ).prod (Measure.infinitePi fun _ : Ioi u => rowLaw μ)) :=
  prod_preserving (W_preserving hν u) (future_preserving hν u) (indep_W_future hν u)

variable (hv : v ∈ Ioo (0 : ℝ) 1) (hlim : DirectionalLimit ν v)
include hv hlim

theorem pinned_future_preserving (t : ℤ) :
    MeasurePreserving (fun s => (pinned t s, future t s)) (ν : Measure State)
      ((pinnedLaw ν).prod (Measure.infinitePi fun _ : Ioi t => rowLaw μ)) :=
  prod_preserving (pinned_preserving hν t) (future_preserving hν t)
    (indep_pinned_future hν hv hlim t)

theorem pinned_W_preserving (htu : t < u) :
    MeasurePreserving (fun s => (pinned t s, W u s)) (ν : Measure State)
      ((pinnedLaw ν).prod (rowLaw μ)) :=
  prod_preserving (pinned_preserving hν t) (W_preserving hν u)
    (indep_pinned_W hν hv hlim htu)

/-- Independence of the three inputs used in (4.5). -/
theorem pinned_W_future_preserving (htu : t < u) :
    MeasurePreserving (fun s => (pinned t s, W u s, future u s)) (ν : Measure State)
      ((pinnedLaw ν).prod ((rowLaw μ).prod (Measure.infinitePi fun _ : Ioi u => rowLaw μ))) := by
  apply prod_preserving (pinned_preserving hν t) (W_future_preserving hν u)
  let f (w : Ioi t → Row) : Row × (Ioi u → Row) :=
    (w ⟨u, htu⟩, fun k => w ⟨k.val, htu.trans k.property⟩)
  have hf : Measurable f := by unfold f; fun_prop
  exact (indep_pinned_future hν hv hlim t).comp measurable_id hf

/-- The law of the pinned row is invariant under update with an independent
row of fresh weights, followed by pinning at the new origin. -/
theorem update_preserving :
    MeasurePreserving (fun a : Row × Row => pin (update a.2 a.1))
      ((pinnedLaw ν).prod (rowLaw μ)) (pinnedLaw ν) := by
  have hm : Measurable (fun a : Row × Row => pin (update a.2 a.1)) :=
    measurable_pin.comp (measurable_update.comp measurable_swap)
  have hp := pinned_W_preserving hν hv hlim (show (0 : ℤ) - 1 < 0 by decide)
  refine ⟨hm, ?_⟩
  rw [← hp.map_eq, Measure.map_map hm hp.measurable]
  refine (Measure.map_congr ?_).trans (pinned_preserving hν 0).map_eq
  filter_upwards [pinned_update hν] with s hs
  exact (hs 0).symm

end LPP.Profile
