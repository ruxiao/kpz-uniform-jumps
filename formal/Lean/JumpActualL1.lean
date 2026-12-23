import JumpActualEdgeL1
import LPP.Model.Uniform
noncomputable section
open MeasureTheory Set Filter Topology Real LPP LPP.Shape LPP.Stationary LPP.Directional LPP.Landscape
open scoped ENNReal
namespace KpzJumpAudit

/-- Choose an outer slope whose entire contact interval is on one
side of a fixed test direction. The recovering ray at that slope is
eventually on the side giving an upper edge bracket. -/
theorem choose_outer_bracket (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : ConditionB μ)
    (p v : ℝ) (hp : (∫ t,t ∂μ)<p) (hv : v∈simplexContacts μ (LPP.Shape.slope μ p))
    (horizontal : Bool) :
    ∃ q c : ℝ,(∫ t,t ∂μ)<q ∧ c∈Icc (0:ℝ) 1 ∧ (if horizontal then c<v else v<c) ∧
      Disjoint (wrongSet horizontal c) (simplexContacts μ (LPP.Shape.slope μ q)) ∧
      ∀ s : State,DirectedState μ q s → ∀ a : Site,∀ᶠ z in contactFilter μ p,
        (if horizontal then Northwest (rayAt s a z) z else Northwest z (rayAt s a z)) := by
  cases horizontal
  · let q := ((∫ t,t ∂μ)+p)/2
    have hq : (∫ t,t ∂μ)<q := by unfold q;linarith
    have hqp : q<p := by unfold q;linarith
    obtain ⟨c,hpC,hqC⟩ := contact_separator hμ hq hqp (ordered_contacts hμ hq hqp)
    obtain ⟨u,hu⟩ := simplex_contacts_nonempty hμ hq
    have hvc : v<c := hpC hv
    have hcu : c<u := hqC hu
    refine ⟨q,c,hq,⟨hv.1.1.trans hvc.le,hcu.le.trans hu.1.2⟩,hvc,?_,?_⟩
    · rw [Set.disjoint_left]
      intro w hw hw'
      have h1 : w≤c := hw.2
      exact (not_lt_of_ge h1) (hqC hw')
    · intro s hs a
      exact eventually_right_ray hμ hq hqp (ordered_contacts hμ hq hqp) hs a
  · let q := p+1
    have hpq : p<q := by unfold q;linarith
    have hq := hp.trans hpq
    obtain ⟨c,hqC,hpC⟩ := contact_separator hμ hp hpq (ordered_contacts hμ hp hpq)
    obtain ⟨u,hu⟩ := simplex_contacts_nonempty hμ hq
    have hvc : c<v := hpC hv
    have hcu : u<c := hqC hu
    refine ⟨q,c,hq,⟨hu.1.1.trans hcu.le,hvc.le.trans hv.1.2⟩,hvc,?_,?_⟩
    · rw [Set.disjoint_left]
      intro w hw hw'
      have h1 : c≤w := hw.1
      exact (not_lt_of_ge h1) (hqC hw')
    · intro s hs a
      exact eventually_left_ray hμ hp hpq (ordered_contacts hμ hp hpq) hs a

/-- L1 convergence of the true edge passage differences at a fixed
contact direction of the actual ConditionB law. The same iid array
supports the middle Busemann field; the auxiliary outer recovering
law is used only to bound its finite-difference approximation. -/
theorem actual_edge_L1 (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : ConditionB μ)
    (p v : ℝ) (hp : (∫ t,t ∂μ)<p) (hv : v∈simplexContacts μ (LPP.Shape.slope μ p))
    {B : BusemannField} {ν : ProbabilityMeasure State} (hν : RecoveringLaw (iidLaw μ) ν)
    (hi : ∀ x,Integrable (fromZero x) (ν : Measure State)) (hB : Represents μ p ν B)
    (horizontal : Bool) (x : Site) (z : ℕ→Site) (hz : InDirection v z) :
    Tendsto (fun n=>∫ ω,|edgeDifference ω horizontal x (z n)-B ω x (edgeEnd horizontal x)| ∂iid μ)
      atTop (𝓝 0) := by
  let y := edgeEnd horizontal x
  have hv' := simplex_contact_interior hμ hp hv
  have hBm : Measurable (fun ω=>B ω x y) :=
    (measurable_pi_apply y).comp ((measurable_pi_apply x).comp hB.1)
  have hiG : Integrable (fun s=>increment s x y) (ν : Measure State) := by
    refine ((hi y).sub (hi x)).congr (ae_of_all _ fun s=>?_)
    change fromZero y s-fromZero x s=increment s x y
    unfold fromZero increment
    ring
  have hiB : Integrable (fun ω=>B ω x y) (iid μ) := by
    apply ((hν.weights_preserving rfl).integrable_comp hBm.aestronglyMeasurable).mp
    apply hiG.congr
    filter_upwards [hB.2.1] with s hs
    exact (hs x y).symm
  obtain ⟨q,c,hq,hc,hside,hdis,horder⟩ := choose_outer_bracket μ hμ p v hp hv horizontal
  have hcompact : IsCompact (wrongSet horizontal c) := by cases horizontal <;> exact isCompact_Icc
  have hne : (wrongSet horizontal c).Nonempty := by
    cases horizontal
    · exact ⟨c,hc.1,le_rfl⟩
    · exact ⟨c,le_rfl,hc.2⟩
  have hsub : wrongSet horizontal c⊆Icc (0:ℝ) 1 := by
    cases horizontal
    · exact Icc_subset_Icc_right hc.2
    · exact Icc_subset_Icc_left hc.1
  obtain ⟨δ,hδ,hgap⟩ := compact_deficit_gap μ hμ q hq _ hcompact hne hsub hdis
  obtain ⟨C,hC,H⟩ := directional_field hμ hq le_rfl
  obtain ⟨ν',B',hν',hh,hi',he',hs',hcl',hrep',hm⟩ := H q (left_mem_Icc.mpr le_rfl)
  have ht := tendsto_contact_of_direction hμ hp hv hz
  have hbracket : ∀ᵐ s ∂(ν' : Measure State),∀ᶠ n in atTop,
      edgeDifference (weights s) horizontal x (z n) ≤ increment s x y := by
    filter_upwards [hs'] with s hs
    filter_upwards [ht.eventually (horder s hs y),hz.eventually_le hv' y] with n hord hyz
    exact edge_upper_of_ray_order s hs.1 horizontal x (z n) hyz hord
  exact edge_L1_with_outer μ hμ hν' v c q C δ hv' hC hδ horizontal x z hz hside hgap hm hi'
    B hB.1 (hB.limit hv) hiB hbracket

/-- A genuine a.s. and L1 Busemann limit for adjacent edges in the
fixed Uniform law. All real interior directions are included; no
limit theorem about the KPZ field is asserted. -/
theorem uniform_edge_L1 (v : ℝ) (hv : v∈Ioo (0:ℝ) 1) :
    ∃ B : BusemannField, Measurable B ∧ BusemannLimit uniformWeights v B ∧
      ∀ (horizontal : Bool) (x : Site) (z : ℕ→Site),InDirection v z →
        Tendsto (fun n=>∫ ω,|edgeDifference ω horizontal x (z n)-B ω x (edgeEnd horizontal x)| ∂iid uniformWeights)
          atTop (𝓝 0) := by
  let d := deriv (simplex uniformWeights) v
  let p := label uniformWeights d
  have hp := mean_lt_label uniform_conditionB d
  have hcontact : v∈simplexContacts uniformWeights (LPP.Shape.slope uniformWeights p) := by
    change v∈simplexContacts uniformWeights (LPP.Shape.slope uniformWeights (label uniformWeights d))
    rw [slope_label uniform_conditionB]
    exact deriv_contact uniform_conditionB hv ((simplex_regular uniform_conditionB).1 _ hv)
  obtain ⟨C,hC,H⟩ := directional_field uniform_conditionB hp le_rfl
  obtain ⟨ν,B,hν,hh,hi,he,hs,hcl,hrep,hm⟩ := H p (left_mem_Icc.mpr le_rfl)
  refine ⟨B,hrep.1,hrep.limit hcontact,?_⟩
  intro horizontal x z hz
  exact actual_edge_L1 uniformWeights uniform_conditionB p v hp hcontact hν hi hrep horizontal x z hz

#print axioms actual_edge_L1
#print axioms uniform_edge_L1
end KpzJumpAudit
