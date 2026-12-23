import JumpSlopeLossTransfer
import JumpStripCoverGood

noncomputable section
open Classical MeasureTheory Set
namespace KpzJumpAudit.FiniteLPP

/-- A preferred full path and the simultaneous good-strip family
are both present with probability at least 1/4. No independence is
asserted between these events. -/
theorem preferred_good_intersection {N T L : ℕ} (μ : Measure ℝᵒᵈ) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ w ∂μ,0≤OrderDual.ofDual w ∧ OrderDual.ofDual w≤1)
    (b d K κ z : ℝ) (x : ℕ) (a : Segment N)
    (haT : Seg.len a=T) (haY : Seg.disp a=preferredPos T μ b d)
    (hG : (1/2:ℝ)≤(Measure.infinitePi (fun _ : Site N=>μ)).real
        (goodStripFamily N T μ b d K κ z x (timeWidth T μ b d K) L)) :
    (1/4:ℝ)≤(Measure.infinitePi (fun _ : Site N=>μ)).real
      (goodStripFamily N T μ b d K κ z x (timeWidth T μ b d K) L ∩
        {ω | -4*timeScale T μ b d≤Seg.score a ω b d}) := by
  let P := Measure.infinitePi (fun _ : Site N=>μ)
  let A := timeScale T μ b d
  let G := goodStripFamily N T μ b d K κ z x (timeWidth T μ b d K) L
  let F := {ω : Site N→ℝᵒᵈ | -4*A≤Seg.score a ω b d}
  have hA : 0<A := zero_lt_one.trans_le (timeScale_ge_one T μ b d)
  have hFmeas : MeasurableSet F := measurableSet_le measurable_const (Seg.score_measurable a b d)
  have hGmeas : MeasurableSet G := goodStripFamily_measurable _ _ _ _ _ _ _ _ _ _ _
  have hneg : endpointNegMean T (preferredY T μ b d) μ b d≤A := by
    have h := preferred_le_timeScale_sub T T le_rfl μ b d
    rw [←preferredY_spec] at h
    linarith
  have hp := preferred_endpoint_loss_upper μ hμ T b d (4*A) (by positivity)
  have hF : P.real Fᶜ≤1/4 := by
    let y := preferredY T μ b d
    have hpre : P.real Fᶜ=(Measure.infinitePi (fun _ : Site T=>μ)).real
        {ω | endpointScore y ω b d < -(4*A)} := by
      subst T
      let E := {ω : Site (Seg.len a)→ℝᵒᵈ | endpointScore (preferredY (Seg.len a) μ b d) ω b d < -(4*A)}
      have hE : MeasurableSet E := measurableSet_lt (endpoint_score_measurable _ _ _) measurable_const
      have he : Fᶜ=(Seg.env a) ⁻¹' E := by
        ext ω
        change ¬ -4*A≤Seg.score a ω b d ↔ endpointScore (preferredY (Seg.len a) μ b d) (Seg.env a ω) b d < -(4*A)
        unfold Seg.score
        have hy : (⟨Seg.disp a,by have := Seg.dispBound a;omega⟩ : Fin (Seg.len a+1))=preferredY (Seg.len a) μ b d := by
          apply Fin.ext
          exact haY
        rw [hy,not_le]
        congr 1 <;> ring
      rw [he]
      unfold Measure.real
      rw [(Seg.env_law a μ).measure_preimage hE.nullMeasurableSet]
    rw [hpre]
    exact hp.trans ((div_le_iff₀ (by positivity : 0<4*A)).2 (by linarith only [hneg]))
  have hcomp : (G∩F)ᶜ=Gᶜ∪Fᶜ := Set.compl_inter _ _
  have H := measureReal_union_le (μ:=P) Gᶜ Fᶜ
  rw [←hcomp,measureReal_compl (hGmeas.inter hFmeas),measureReal_compl hGmeas,probReal_univ] at H
  change (1/2:ℝ)≤P.real G at hG
  change (1/4:ℝ)≤P.real (G∩F)
  linarith only [H,hF,hG]

#print axioms preferred_good_intersection
end KpzJumpAudit.FiniteLPP
