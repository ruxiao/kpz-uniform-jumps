module

public import LPP.Directional.BracketContacts
public import LPP.Directional.MaximalHorizontal
public import LPP.Shape.Symmetry
public import LPP.Shape.UniformStationary

/-!
# Coordinate exchange for directional limits, pp. 51–52

On a fixed sequence in a contact direction the limit is a measurable
function of the weights. Under exchange of the coordinate axes this same
function realizes the increment with the two labels exchanged.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace LPP.Directional
open Stationary Shape Landscape

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p v : ℝ}
  {ν ν' : ProbabilityMeasure State}

/-- The simultaneous directional limits on the contact interval of one label. -/
def HasContactLimits (μ : Measure ℝ) [IsProbabilityMeasure μ] (p : ℝ)
    (ν : ProbabilityMeasure State) : Prop :=
  ∀ᵐ s ∂(ν : Measure State), ∀ v ∈ simplexContacts μ (Shape.slope μ p),
    ∀ (x y : Site) (z : ℕ → Site), InDirection v z →
      Tendsto (fun n ↦ passageTo (weights s) x (z n) - passageTo (weights s) y (z n))
        atTop (𝓝 (increment s x y))

theorem swap_direction {z : ℕ → Site} (hz : InDirection v z) :
    InDirection (1-v) (fun n => (z n).swap) := by
  have he (x : Site) : lengthOne x.swap = lengthOne x := add_comm _ _
  constructor
  · simpa only [he] using hz.1
  · simp only [he, Prod.fst_swap, Prod.snd_swap, sub_sub_cancel]
    exact ((continuous_snd.tendsto _).comp hz.2).prodMk_nhds
      ((continuous_fst.tendsto _).comp hz.2)

theorem passageTo_transpose (ω : Site → ℝ) (x z : Site) :
    passageTo (transposeWeights ω) x z = passageTo ω x.swap z.swap := by
  by_cases h : x ≤ z
  · have hs : x.swap ≤ z.swap := ⟨h.2, h.1⟩
    simp only [passageTo, dite_eq_left h, dite_eq_left hs, passage_transpose]
  · have hs : ¬x.swap ≤ z.swap := fun he => h ⟨he.2, he.1⟩
    simp only [passageTo, dite_eq_right h, dite_eq_right hs]

private theorem measurable_passageTo (x z : Site) :
    Measurable (fun ω => passageTo ω x z) := by
  by_cases h : x ≤ z
  · simp only [passageTo, dite_eq_left h]
    exact measurable_passage h
  · simp only [passageTo, dite_eq_right h]
    exact measurable_const

/-- Equality of centered increment norms for reflected labels. This works
for any two laws realizing the directional limits. -/
theorem centered_reflect (hμ : ConditionB μ) (hp : (∫ t, t ∂μ) < p)
    (hν : RecoveringLaw (iidLaw μ) ν) (hν' : RecoveringLaw (iidLaw μ) ν')
    (h : HasContactLimits μ p ν) (h' : HasContactLimits μ (price μ p) ν')
    (x y : Site) (r : ℝ≥0∞) :
    eLpNorm (centered p (price μ p) x y) r (ν : Measure State) =
      eLpNorm (centered (price μ p) p x.swap y.swap) r (ν' : Measure State) := by
  obtain ⟨v,hv⟩ := simplex_contacts_nonempty hμ hp
  obtain ⟨z,hz⟩ := direction_exists (simplex_contact_interior hμ hp hv)
  have hv' : 1-v ∈ simplexContacts μ (Shape.slope μ (price μ p)) := by
    rw [show Shape.slope μ (price μ p) = -Shape.slope μ p by
      unfold Shape.slope
      rw [price_price hμ hp, neg_sub]]
    exact reflect_simplex_contact hμ hv
  let f (ω : Site → ℝ) := liminf (fun n => passageTo ω x (z n) - passageTo ω y (z n))
    atTop - (p * ((y-x).1 : ℝ) + price μ p * (y-x).2)
  have hf : Measurable f :=
    (Measurable.liminf (fun n => (measurable_passageTo x (z n)).sub
      (measurable_passageTo y (z n)))).sub measurable_const
  have he : centered p (price μ p) x y =ᵐ[(ν : Measure State)] f ∘ weights := by
    filter_upwards [h] with s hs
    simp only [centered, Function.comp_apply, f, (hs v hv x y z hz).liminf_eq]
  have he' : centered (price μ p) p x.swap y.swap =ᵐ[(ν' : Measure State)]
      f ∘ (transposeWeights ∘ weights) := by
    filter_upwards [h'] with s hs
    have ht := hs _ hv' x.swap y.swap _ (swap_direction hz)
    simp only [centered, Function.comp_apply, f, passageTo_transpose, ht.liminf_eq,
      Prod.fst_sub, Prod.snd_sub, Prod.fst_swap, Prod.snd_swap]
    rw [add_comm]
  rw [eLpNorm_congr_ae he, eLpNorm_congr_ae he',
    eLpNorm_comp_measurePreserving hf.aestronglyMeasurable
      (hν.weights_preserving (μ := μ) rfl),
    eLpNorm_comp_measurePreserving hf.aestronglyMeasurable
      ((iid_transpose μ).comp (hν'.weights_preserving (μ := μ) rfl))]

end LPP.Directional
