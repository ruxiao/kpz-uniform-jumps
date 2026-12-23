module

public import LPP.Directional.Limits
public import LPP.Directional.BracketMeasurable
public import LPP.Directional.Reflect

/-! # Proposition 4.1, pp. 48–52 -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace LPP.Directional
open Stationary Shape Landscape LowerTail

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p p₀ p₁ : ℝ}

theorem contact_limits (hμ : ConditionB μ) : ContactLaws μ := by
  intro p hp
  obtain ⟨ν,hν,hh,hi,he,hd⟩ := stationary_increments hμ hp
  refine ⟨ν,hν,hh,hi,he,?_⟩
  filter_upwards [stationary_limit hμ hp hν (hν.localRule.and hd)] with s hs v hv x y z hz
  exact (hs x y).comp (tendsto_contact_of_direction hμ hp hv hz)

/-- On the original i.i.d. array, one measurable field works for the whole
contact interval of this fixed label, including all pairs of lattice sites. -/
def Represents (μ : Measure ℝ) [IsProbabilityMeasure μ] (p : ℝ)
    (ν : ProbabilityMeasure State) (B : BusemannField) : Prop :=
  Measurable B ∧
  (∀ᵐ s ∂(ν : Measure State), ∀ x y, B (weights s) x y = increment s x y) ∧
  (∀ᵐ ω ∂iid μ, ∀ x y : Site,
    Tendsto (fun z => passageTo ω x z - passageTo ω y z)
      (contactFilter μ p) (𝓝 (B ω x y))) ∧
  ∀ᵐ ω ∂iid μ, ∀ v ∈ simplexContacts μ (Shape.slope μ p),
    ∀ (x y : Site) (z : ℕ → Site), InDirection v z →
      Tendsto (fun n => passageTo ω x (z n) - passageTo ω y (z n))
        atTop (𝓝 (B ω x y))

theorem Represents.limit {ν : ProbabilityMeasure State} {B : BusemannField}
    (h : Represents μ p ν B) {v : ℝ} (hv : v ∈ simplexContacts μ (Shape.slope μ p)) :
    BusemannLimit μ v B :=
  h.2.2.2.mono fun _ he => he v hv

/-- The simultaneous realization in Proposition 4.1, with moments uniform
on a compact label interval. The origin for (4.3) may be any lattice site. -/
theorem directional_field (hμ : ConditionB μ) (hp₀ : (∫ t, t ∂μ) < p₀)
    (hI : p₀ ≤ p₁) :
    ∃ C : ℝ, 0 < C ∧ ∀ p ∈ Icc p₀ p₁, ∃ (ν : ProbabilityMeasure State) (B : BusemannField),
      RecoveringLaw (iidLaw μ) ν ∧ HorizontalMoments ν p (horizontalConstant (p+1)) ∧
      (∀ v, Integrable (fromZero v) (ν : Measure State)) ∧
      (∀ x y : Site, (∫ s, increment s x y ∂(ν : Measure State)) =
        p * (y-x).1 + price μ p * (y-x).2) ∧
      (∀ᵐ s ∂(ν : Measure State), DirectedState μ p s) ∧
      HasContactLimits μ p ν ∧ Represents μ p ν B ∧
      ∀ x u : Site, u = (1,0) ∨ u = (0,1) ∨ u = (1,-1) →
      ∀ r : ℝ, 1 ≤ r → ∀ k : ℕ,
        eLpNorm (centeredMax p (price μ p) x u k) (ENNReal.ofReal r)
          (ν : Measure State) ≤ ENNReal.ofReal (C * r * Real.sqrt k) := by
  obtain ⟨C,hC,hmax⟩ := uniform_maximal hμ (contact_limits hμ) hp₀ hI
  refine ⟨C,hC,?_⟩
  intro p hp
  have hp' := hp₀.trans_le hp.1
  obtain ⟨ν,hν,hh,hi,he,hd⟩ := stationary_increments hμ hp'
  have hs : ∀ᵐ s ∂(ν : Measure State), DirectedState μ p s := hν.localRule.and hd
  have hl := stationary_limit hμ hp' hν hs
  have hc : HasContactLimits μ p ν :=
    hl.mono fun _ h _ hv x y _ hz => (h x y).comp (tendsto_contact_of_direction hμ hp' hv hz)
  obtain ⟨B,hB⟩ := busemann_field hμ hp' hν hl
  exact ⟨ν,B,hν,hh,hi,he,hs,hc,hB,hmax p hp hν hh hc⟩

/-- The limit in (1.1) exists for each fixed interior direction under (B). -/
theorem busemann_exists (hμ : ConditionB μ) {v : ℝ} (hv : v ∈ Ioo (0:ℝ) 1) :
    ∃ B : BusemannField, Measurable B ∧ BusemannLimit μ v B := by
  let d := deriv (simplex μ) v
  have hp := mean_lt_label hμ d
  obtain ⟨_,_,h⟩ := directional_field hμ hp le_rfl
  obtain ⟨ν,B,_,_,_,_,_,_,hr,_⟩ := h _ (left_mem_Icc.mpr le_rfl)
  refine ⟨B,hr.1,hr.limit ?_⟩
  rw [slope_label hμ]
  exact deriv_contact hμ hv ((simplex_regular hμ).1 v hv)

end LPP.Directional
