module

public import LPP.Directional.Bracket
public import LPP.Directional.Fiber
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable

/-!
# A measurable Busemann field on the weight space, p. 51

One fixed deterministic sequence determines the field. A state over almost
every weight array realizes the simultaneous limits. This transfers the
whole contact-interval assertion without any uncountable intersection of
full-measure sets.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology

namespace LPP.Directional
open Stationary Shape Landscape

/-- A measurable candidate, defined also on weights for which the chosen
passage differences do not converge. -/
def sequenceField (z : ℕ → Site) : BusemannField := fun ω x y =>
  limUnder atTop (fun n => passageTo ω x (z n) - passageTo ω y (z n))

theorem passageTo_measurable (x z : Site) : Measurable fun ω => passageTo ω x z := by
  by_cases h : x ≤ z
  · simp only [passageTo, dite_eq_left h]
    exact measurable_passage h
  · simp only [passageTo, dite_eq_right h]
    exact measurable_const

theorem measurable_sequenceField (z : ℕ → Site) : Measurable (sequenceField z) := by
  refine Measurable.of_eval fun x => Measurable.of_eval fun y => ?_
  exact (StronglyMeasurable.limUnder (l := atTop)
    (f := fun n ω => passageTo ω x (z n) - passageTo ω y (z n))
    (fun n => ((passageTo_measurable x (z n)).sub
      (passageTo_measurable y (z n))).stronglyMeasurable)).measurable

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : ℝ}
  {ν : ProbabilityMeasure State}

theorem sequenceField_eq_increment {z : ℕ → Site}
    (hz : Tendsto z atTop (contactFilter μ p)) {s : State}
    (hs : ∀ x y : Site, Tendsto (fun w =>
      passageTo (weights s) x w - passageTo (weights s) y w)
        (contactFilter μ p) (𝓝 (increment s x y))) (x y : Site) :
    sequenceField z (weights s) x y = increment s x y :=
  ((hs x y).comp hz).limUnder_eq

/-- Transferring the simultaneous limit from a stationary law to the weights.
The conclusion includes convergence on the terminal filter and along all
sequences in each individual contact direction. -/
theorem busemann_field (hμ : ConditionB μ) (hp : (∫ t, t ∂μ) < p)
    (hν : RecoveringLaw (iidLaw μ) ν)
    (h : ∀ᵐ s ∂(ν : Measure State), ∀ x y : Site,
      Tendsto (fun z => passageTo (weights s) x z - passageTo (weights s) y z)
        (contactFilter μ p) (𝓝 (increment s x y))) :
    ∃ B : BusemannField, Measurable B ∧
      (∀ᵐ s ∂(ν : Measure State), ∀ x y, B (weights s) x y = increment s x y) ∧
      (∀ᵐ ω ∂iid μ, ∀ x y : Site,
        Tendsto (fun z => passageTo ω x z - passageTo ω y z)
          (contactFilter μ p) (𝓝 (B ω x y))) ∧
      ∀ᵐ ω ∂iid μ, ∀ v ∈ simplexContacts μ (Shape.slope μ p),
        ∀ (x y : Site) (z : ℕ → Site), InDirection v z →
          Tendsto (fun n => passageTo ω x (z n) - passageTo ω y (z n))
            atTop (𝓝 (B ω x y)) := by
  obtain ⟨v,hv⟩ := simplex_contacts_nonempty hμ hp
  obtain ⟨z,hz⟩ := direction_exists (simplex_contact_interior hμ hp hv)
  have ht := tendsto_contact_of_direction hμ hp hv hz
  have he := h.mono fun _ hs => sequenceField_eq_increment ht hs
  have hw : ∀ᵐ ω ∂iid μ, ∀ x y : Site,
      Tendsto (fun w => passageTo ω x w - passageTo ω y w)
        (contactFilter μ p) (𝓝 (sequenceField z ω x y)) := by
    filter_upwards [fiber_exists (hν.weights_preserving (μ := μ) rfl) (h.and he)] with ω hω
    obtain ⟨s,rfl,hs,hs'⟩ := hω
    intro x y
    rw [hs' x y]
    exact hs x y
  refine ⟨sequenceField z, measurable_sequenceField z, he, hw, ?_⟩
  filter_upwards [hw] with ω hω u hu x y w hdir
  exact (hω x y).comp (tendsto_contact_of_direction hμ hp hu hdir)

end LPP.Directional
