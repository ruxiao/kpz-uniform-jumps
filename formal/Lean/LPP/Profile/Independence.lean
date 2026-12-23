module

public import LPP.Profile.Weights
public import LPP.Landscape.ActualBusemann

/-!
# The pinned profile is independent of all future rows, p. 52

At layer `t`, a departure path from any station uses only original layers
of index at least `-t`. Thus taking a pointwise limsup along one deterministic
sequence in the prescribed direction gives a past-measurable version of the
pinned row. This argument only uses within-layer differences of heights.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set ProbabilityTheory Filter Topology

namespace LPP.Profile
open Stationary Landscape

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {ν : ProbabilityMeasure State} {v : ℝ}

/-- The past includes the weight row at the present time. -/
def pastSites (t : ℤ) : Set Site := {x | -t ≤ layer x}

def past (t : ℤ) (s : State) (x : pastSites t) := weights s x

@[instance_reducible] def pastSigma (t : ℤ) : MeasurableSpace State :=
  MeasurableSpace.comap (past t) inferInstance

theorem measurable_past_weight (t : ℤ) {x : Site} (hx : -t ≤ layer x) :
    Measurable[pastSigma t] (fun s => weights s x) :=
  (measurable_pi_apply (X := fun _ : pastSites t => ℝ) ⟨x, hx⟩).comp (comap_measurable _)

theorem measurable_past_passage (t i : ℤ) (z : Site) :
    Measurable[pastSigma t] (fun s => passageTo (weights s) (-(site i t)) z) := by
  let _ : MeasurableSpace State := pastSigma t
  unfold passageTo
  split
  · apply measurable_passage_of_layers (W := weights)
    intro x hx _
    rw [layer_neg_site] at hx
    exact measurable_past_weight t hx
  · exact measurable_const

/-- A version defined for every sample, even off the full-measure limit event. -/
def pastProfile (t : ℤ) (z : ℕ → Site) (s : State) : Row := fun i =>
  limsup (fun n => passageTo (weights s) (-(site i t)) (z n) -
    passageTo (weights s) (-(site 0 t)) (z n)) atTop

theorem measurable_pastProfile (t : ℤ) (z : ℕ → Site) :
    Measurable[pastSigma t] (pastProfile t z) := by
  let _ : MeasurableSpace State := pastSigma t
  exact Measurable.of_eval fun i => Measurable.limsup fun n =>
    (measurable_past_passage t i (z n)).sub (measurable_past_passage t 0 (z n))

theorem indep_past_future (hν : RecoveringLaw (iidLaw μ) ν) (t : ℤ) :
    IndepFun (past t) (future t) (ν : Measure State) := by
  have hi := (weights_independent hν).indepFun_set (pastSites t) (pastSites t)ᶜ
    disjoint_compl_right (fun x => (measurable_pi_apply x).comp continuous_weights.measurable)
  let e (u : Ioi t) (i : ℤ) : ↥((pastSites t)ᶜ) :=
    ⟨-(site i u.val), by
      change ¬ -t ≤ layer (-(site i u.val))
      rw [layer_neg_site]
      exact not_le.mpr (neg_lt_neg u.property)⟩
  have hf : Measurable (fun w : ↥((pastSites t)ᶜ) → ℝ => fun u i => w (e u i)) :=
    Measurable.of_eval fun _ => Measurable.of_eval fun _ => measurable_pi_apply _
  exact hi.comp measurable_id hf

theorem indep_future_of_measurable_past (hν : RecoveringLaw (iidLaw μ) ν)
    {t : ℤ} {E : Type*} [MeasurableSpace E] {X : State → E} (hX : Measurable[pastSigma t] X) :
    IndepFun X (future t) (ν : Measure State) := by
  rw [IndepFun_iff_Indep]
  exact indep_of_indep_of_le_left
    ((IndepFun_iff_Indep ..).mp (indep_past_future hν t)) hX.comap_le

/-- The simultaneous directional limit (1.1) at one prescribed interior direction. -/
def DirectionalLimit (ν : ProbabilityMeasure State) (v : ℝ) : Prop :=
  ∀ᵐ s ∂(ν : Measure State), ∀ (x y : Site) (z : ℕ → Site), InDirection v z →
    Tendsto (fun n => passageTo (weights s) x (z n) - passageTo (weights s) y (z n))
      atTop (𝓝 (increment s x y))

theorem pastProfile_eq_pinned (hlim : DirectionalLimit ν v) {z : ℕ → Site}
    (hz : InDirection v z) (t : ℤ) :
    pastProfile t z =ᵐ[(ν : Measure State)] pinned t := by
  filter_upwards [hlim] with s hs
  funext i
  rw [pinned_eq_increment]
  exact (hs _ _ z hz).limsup_eq

theorem pinned_past_version (hv : v ∈ Ioo (0 : ℝ) 1) (hlim : DirectionalLimit ν v)
    (t : ℤ) : ∃ X : State → Row, Measurable[pastSigma t] X ∧ X =ᵐ[(ν : Measure State)] pinned t := by
  obtain ⟨z, hz⟩ := direction_exists hv
  exact ⟨_, measurable_pastProfile t z, pastProfile_eq_pinned hlim hz t⟩

variable (hν : RecoveringLaw (iidLaw μ) ν) (hv : v ∈ Ioo (0 : ℝ) 1)
  (hlim : DirectionalLimit ν v)
include hν hv hlim

/-- The pinned row is independent of the entire future weight array. -/
theorem indep_pinned_future (t : ℤ) :
    IndepFun (pinned t) (future t) (ν : Measure State) := by
  obtain ⟨_, hX, he⟩ := pinned_past_version hv hlim t
  exact (indep_future_of_measurable_past hν hX).congr he (ae_eq_refl _)

theorem indep_pinned_W {t u : ℤ} (htu : t < u) :
    IndepFun (pinned t) (W u) (ν : Measure State) :=
  (indep_pinned_future hν hv hlim t).comp measurable_id (measurable_pi_apply (X := fun _ : Ioi t => Row) ⟨u, htu⟩)

end LPP.Profile
