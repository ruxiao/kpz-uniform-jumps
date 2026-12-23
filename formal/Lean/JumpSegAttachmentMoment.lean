import JumpSegment
import JumpStripStart

noncomputable section
open MeasureTheory Set
namespace KpzJumpAudit.FiniteLPP

theorem Seg.neg_integrable {N : ℕ} (a : Segment N) (μ : Measure ℝᵒᵈ)
    [IsProbabilityMeasure μ] (hμ : ∀ᵐ w ∂μ,0≤OrderDual.ofDual w ∧ OrderDual.ofDual w≤1)
    (b d : ℝ) :
    Integrable (fun ω => max 0 (-Seg.score a ω b d))
      (Measure.infinitePi (fun _ : Site N => μ)) := by
  exact (Seg.env_law a μ).integrable_comp_of_integrable
    (endpoint_neg_integrable ⟨Seg.disp a,by have := Seg.dispBound a;omega⟩ μ hμ b d)

theorem Seg.neg_mean_eq {N : ℕ} (a : Segment N) (μ : Measure ℝᵒᵈ)
    [IsProbabilityMeasure μ] (b d : ℝ) :
    (∫ ω,max 0 (-Seg.score a ω b d) ∂Measure.infinitePi (fun _ : Site N => μ))=
      endpointNegMean (Seg.len a) ⟨Seg.disp a,by have := Seg.dispBound a;omega⟩ μ b d := by
  let y : Fin (Seg.len a+1) := ⟨Seg.disp a,by have := Seg.dispBound a;omega⟩
  have H := integral_map_of_stronglyMeasurable
    (μ := Measure.infinitePi (fun _ : Site N => μ))
    (Seg.env_law a μ).measurable
    ((measurable_const (a := (0:ℝ))).max (endpoint_score_measurable y b d).neg).stronglyMeasurable
  rw [(Seg.env_law a μ).map_eq] at H
  exact H.symm

/-- Markov bound on the combined negative parts of two actual outer
segments. The two outer segments need not be independent. -/
theorem Seg.attachment_good {N : ℕ} (a c : Segment N)
    (μ : Measure ℝᵒᵈ) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ w ∂μ,0≤OrderDual.ofDual w ∧ OrderDual.ofDual w≤1)
    (b d K A ε : ℝ) (u : ℕ) (hA : 0<A)
    (ha : Seg.len a=u) (hc : Seg.len c=u)
    (hfree : freeMean u μ b d≤0)
    (hya : Seg.disp a∈timeBand u μ b d K) (hyc : Seg.disp c∈timeBand u μ b d K)
    (he : 2*(K+1)*timeScale u μ b d≤ε*(A/8)) :
    1-ε≤(Measure.infinitePi (fun _ : Site N => μ)).real
      {ω | max 0 (-Seg.score a ω b d)+max 0 (-Seg.score c ω b d)≤A/8} := by
  let P := Measure.infinitePi (fun _ : Site N => μ)
  let F := fun ω => max 0 (-Seg.score a ω b d)+max 0 (-Seg.score c ω b d)
  let E : Set (Site N → ℝᵒᵈ) := {ω | F ω≤A/8}
  have hmF : Measurable F := (measurable_const.max (Seg.score_measurable a b d).neg).add
    (measurable_const.max (Seg.score_measurable c b d).neg)
  have hmE : MeasurableSet E := measurableSet_le hmF measurable_const
  have hia := Seg.neg_integrable a μ hμ b d
  have hic := Seg.neg_integrable c μ hμ b d
  have hma : (∫ ω,max 0 (-Seg.score a ω b d) ∂P)≤(K+1)*timeScale u μ b d := by
    rw [Seg.neg_mean_eq]
    have H := band_endpoint_neg_mean (Seg.len a) ⟨Seg.disp a,by have := Seg.dispBound a;omega⟩ μ hμ b d K
      (by rwa [ha]) (by change Seg.disp a∈timeBand (Seg.len a) μ b d K; rwa [ha])
    exact H.trans_eq (by rw [ha])
  have hmc : (∫ ω,max 0 (-Seg.score c ω b d) ∂P)≤(K+1)*timeScale u μ b d := by
    rw [Seg.neg_mean_eq]
    have H := band_endpoint_neg_mean (Seg.len c) ⟨Seg.disp c,by have := Seg.dispBound c;omega⟩ μ hμ b d K
      (by rwa [hc]) (by change Seg.disp c∈timeBand (Seg.len c) μ b d K; rwa [hc])
    exact H.trans_eq (by rw [hc])
  have hmean : (∫ ω,F ω ∂P)≤2*(K+1)*timeScale u μ b d := by
    unfold F
    rw [integral_add hia hic]
    linarith only [hma,hmc]
  have hsub : Eᶜ⊆{ω | A/8≤F ω} := by
    intro ω hw
    exact (lt_of_not_ge (show ¬ F ω≤A/8 from hw)).le
  have hmark := mul_meas_ge_le_integral_of_nonneg (μ := P) (f := F)
    (Filter.Eventually.of_forall fun ω => add_nonneg (le_max_left _ _) (le_max_left _ _))
    (hia.add hic) (A/8)
  have H := (mul_le_mul_of_nonneg_left (measureReal_mono (μ := P) hsub) (by positivity : 0≤A/8)).trans
    (hmark.trans (hmean.trans he))
  rw [measureReal_compl hmE,probReal_univ] at H
  have H' : 1-P.real E≤ε := by
    by_contra! hh
    have hlt := mul_lt_mul_of_pos_left hh (by positivity : 0<A/8)
    nlinarith only [H,hlt]
  change 1-ε≤P.real E
  linarith only [H']

#print axioms Seg.attachment_good
end KpzJumpAudit.FiniteLPP
