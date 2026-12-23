module

public import LPP.Directional.Bracket
public import LPP.Directional.CostShape
public import LPP.Directional.Neighbor

/-! # Identification of the stationary field as the directional limit, p. 51 -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology

namespace LPP.Directional
open Stationary Shape Landscape

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : ℝ} {ν : ProbabilityMeasure State}

theorem east_brackets (hμ : ConditionB μ) (hp : (∫ t, t ∂μ) < p)
    (hν : RecoveringLaw (iidLaw μ) ν)
    (hd : ∀ᵐ s ∂(ν : Measure State), DirectedState μ p s) (x : Site) :
    ∀ᵐ s ∂(ν : Measure State), SmallBrackets μ p s x (east x) := by
  refine fiber_squeeze (hν.weights_preserving rfl) hd (fun s => increment s x (east x))
    (fun s => EdgeBracket μ p s x (east x)) ?_
  intro δ hδ
  obtain ⟨a,b,ha,hap,hpb,he,_⟩ := neighbors hμ hp hδ
  obtain ⟨α,hα,hda,hfa,_,hia,_⟩ := edge_law hμ ha x
  obtain ⟨β,hβ,hdb,hfb,_,hib,_⟩ := edge_law hμ (hp.trans hpb) x
  refine ⟨α,β,DirectedState μ a,DirectedState μ b,hα,hβ,hda,hdb,hfa,hfb,
    by rw [hib,hia]; exact he,?_⟩
  intro s u v hs hu hv hw₁ hw₂
  have h := (bracket hμ ha hap hpb (ordered_contacts hμ ha hap)
    (ordered_contacts hμ hp hpb) hu hs hv hw₁ hw₂ x).1
  exact ⟨h.1.1.trans h.1.2,h⟩

theorem north_brackets (hμ : ConditionB μ) (hp : (∫ t, t ∂μ) < p)
    (hν : RecoveringLaw (iidLaw μ) ν)
    (hd : ∀ᵐ s ∂(ν : Measure State), DirectedState μ p s) (x : Site) :
    ∀ᵐ s ∂(ν : Measure State), SmallBrackets μ p s x (north x) := by
  refine fiber_squeeze (hν.weights_preserving rfl) hd (fun s => increment s x (north x))
    (fun s => EdgeBracket μ p s x (north x)) ?_
  intro δ hδ
  obtain ⟨a,b,ha,hap,hpb,_,he⟩ := neighbors hμ hp hδ
  obtain ⟨α,hα,hda,_,hfa,_,hia⟩ := edge_law hμ ha x
  obtain ⟨β,hβ,hdb,_,hfb,_,hib⟩ := edge_law hμ (hp.trans hpb) x
  refine ⟨β,α,DirectedState μ b,DirectedState μ a,hβ,hα,hdb,hda,hfb,hfa,
    by rw [hib,hia]; exact he,?_⟩
  intro s u v hs hu hv hw₁ hw₂
  have h := (bracket hμ ha hap hpb (ordered_contacts hμ ha hap)
    (ordered_contacts hμ hp hpb) hv hs hu hw₂ hw₁ x).2
  exact ⟨h.1.1.trans h.1.2,h⟩

/-- Simultaneous convergence for every starting pair, as the distance of the
target direction to the entire contact set goes to zero. -/
theorem stationary_limit (hμ : ConditionB μ) (hp : (∫ t, t ∂μ) < p)
    (hν : RecoveringLaw (iidLaw μ) ν)
    (hd : ∀ᵐ s ∂(ν : Measure State), DirectedState μ p s) :
    ∀ᵐ s ∂(ν : Measure State), ∀ x y : Site,
      Tendsto (fun z => passageTo (weights s) x z - passageTo (weights s) y z)
        (contactFilter μ p) (𝓝 (increment s x y)) := by
  filter_upwards [ae_all_iff.mpr (east_brackets hμ hp hν hd),
    ae_all_iff.mpr (north_brackets hμ hp hν hd)] with s he hn
  exact tendsto_of_brackets he hn

end LPP.Directional
