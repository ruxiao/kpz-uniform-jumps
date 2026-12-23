import JumpUniformFullLoss

noncomputable section
open Classical MeasureTheory Set LPP.Shape LPP.Landscape
namespace KpzJumpAudit.FiniteLPP

/-- Full-duration terminal loss from the start loss by the exact
finite half-turn, with one weight of endpoint correction. -/
theorem terminal_loss_from_start {N T i W : ℕ} (hTN : T≤N)
    (hW : 0<W) (hi : T≤ i) (hN : i+W≤N)
    (μ : Measure ℝᵒᵈ) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ w ∂μ,0≤OrderDual.ofDual w ∧ OrderDual.ofDual w≤1)
    (b d A B p₀ : ℝ) (hA : 1≤A)
    (hp : p₀≤(Measure.infinitePi (fun _ : Site N=>μ)).real
      (segEvent N (middleWindowPred 0 T (N-(i+W-1)) W false) b d (-(B+1)*A))ᶜ) :
    p₀≤(Measure.infinitePi (fun _ : Site N=>μ)).real
      (segEvent N (middleWindowPred 0 T i W true) b d (-B*A))ᶜ := by
  let M := Measure.infinitePi (fun _ : Site N=>μ)
  let G : Set (Site N → ℝᵒᵈ) := {ω | ∀ w,0≤OrderDual.ofDual (ω w) ∧ OrderDual.ofDual (ω w)≤1}
  let f (ω : Site N → ℝᵒᵈ) (w : Site N) := ω (stripReflect N T hTN w)
  let E := (segEvent N (middleWindowPred 0 T (N-(i+W-1)) W false) b d (-(B+1)*A))ᶜ
  let F := (segEvent N (middleWindowPred 0 T i W true) b d (-B*A))ᶜ
  have hG : ∀ᵐ x ∂M,x∈G := ae_all_iff.mpr fun w =>
    (measurePreserving_eval_infinitePi (fun _ : Site N => μ) w).quasiMeasurePreserving.ae hμ
  have hsub : f ⁻¹' E ∩ G⊆F := by
    intro ω ⟨he,hg⟩ hbad
    obtain ⟨a,ha,haS⟩ := hbad
    have ha0 := ha.1
    have haT := ha.2.1
    have hx : i≤Seg.endPos a ∧ Seg.endPos a< i+W := ha.2.2
    have htime : Seg.endTime a≤T := by unfold Seg.endTime;omega
    have hspace : Seg.len a≤Seg.endPos a := by omega
    let c := Seg.reverse T a hTN htime hspace
    have hc : middleWindowPred 0 T (N-(i+W-1)) W false c := by
      refine ⟨?_,haT,?_⟩
      · change T-Seg.endTime a=0
        unfold Seg.endTime;omega
      · change N-(i+W-1)≤N-Seg.endPos a ∧ N-Seg.endPos a<N-(i+W-1)+W
        omega
    obtain ⟨q,hq⟩ := endpointScore_attained ⟨Seg.disp a,by have := Seg.dispBound a;omega⟩ (Seg.env a ω) b d
    change Seg.score a ω b d=prefixScore (Seg.env a ω) b d q (Seg.len a) at hq
    have H := Seg.reverse_score T a hTN htime hspace q ω b d
    change prefixScore (Seg.env a ω) b d q (Seg.len a)=
      prefixScore (Seg.env c (f ω)) b d (reversePath q) (Seg.len a)+
      OrderDual.ofDual (Seg.env a ω (vertex q (Seg.len a)))-
      OrderDual.ofDual (Seg.env a ω (vertex q 0)) at H
    have h1 := (hg (translateSite N (Seg.startTime a) (Seg.startPos a) (Seg.len a)
      (Seg.timeBound a) (Seg.spaceBound a) (vertex q (Seg.len a)))).2
    have h2 := (hg (translateSite N (Seg.startTime a) (Seg.startPos a) (Seg.len a)
      (Seg.timeBound a) (Seg.spaceBound a) (vertex q 0))).1
    change OrderDual.ofDual (Seg.env a ω (vertex q (Seg.len a)))≤1 at h1
    change 0≤OrderDual.ofDual (Seg.env a ω (vertex q 0)) at h2
    have hmax : prefixScore (Seg.env c (f ω)) b d (reversePath q) (Seg.len a)≤Seg.score c (f ω) b d := by
      let e : Fin (Seg.len c+1) := ⟨Seg.disp c,by have := Seg.dispBound c;omega⟩
      change prefixScore (Seg.env c (f ω)) b d (reversePath q) (Seg.len c)≤endpointScore e (Seg.env c (f ω)) b d
      exact (endpointScore_le_iff e (Seg.env c (f ω)) b d _).mp le_rfl (reversePath q)
    exact he ⟨c,hc,by linarith only [H,h1,h2,hmax,hq,haS,hA]⟩
  have hpre : M.real (f ⁻¹' E)=M.real E :=
    (stripReflect_law N T hTN μ).measureReal_preimage (segEvent_measurable _ _ _ _ _).compl.nullMeasurableSet
  have hAE : f ⁻¹' E ∩ G =ᵐ[M] f ⁻¹' E := by
    filter_upwards [hG] with x hx
    simp [hx]
  have hprob : M.real (f ⁻¹' E ∩ G)=M.real (f ⁻¹' E) := by
    unfold Measure.real
    rw [measure_congr hAE]
  exact hp.trans (hpre.symm.le.trans (hprob.symm.le.trans (measureReal_mono (μ:=M) hsub)))

#print axioms terminal_loss_from_start
end KpzJumpAudit.FiniteLPP
