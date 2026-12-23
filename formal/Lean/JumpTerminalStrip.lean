import JumpStripReverse

set_option maxHeartbeats 800000

noncomputable section
open MeasureTheory Set
namespace KpzJumpAudit.FiniteLPP

theorem normalizedStartStrip_measurable (N T : ℕ) (μ : Measure ℝᵒᵈ) (b d K κ x0 z : ℝ) :
    MeasurableSet (normalizedStartStrip N T μ b d K κ x0 z) := by
  let v := (preferredPos T μ b d:ℝ)/T
  let W := timeWidth T μ b d K
  let A := timeScale T μ b d
  let P (a : Segment N) (p : Path (Seg.len a) ⟨Seg.disp a,by have := Seg.dispBound a;omega⟩)
      (t u : ℕ) := t≤Seg.len a ∧ u≤Seg.len a ∧ Seg.endTime a≤T ∧
      x0≤Seg.pathMoving a p v 0 ∧ Seg.pathMoving a p v 0≤x0+W
  have he : normalizedStartStrip N T μ b d K κ x0 z =
      ⋃ a : Segment N, ⋃ p : Path (Seg.len a) ⟨Seg.disp a,by have := Seg.dispBound a;omega⟩,
      ⋃ t : ℕ, ⋃ u : ℕ, ⋃ (_ : P a p t u),
        {ω | z<(prefixScore (Seg.env a ω) b d p (Seg.len a)-prefixScore (Seg.env a ω) b d p 0)/A+
          κ*|Seg.pathMoving a p v t-Seg.pathMoving a p v u|/W} := by
    ext x
    simp only [mem_iUnion,mem_setOf_eq]
    constructor
    · rintro ⟨a,p,t,u,ht,hu,hT,hlo,hhi,hs⟩
      exact ⟨a,p,t,u,⟨ht,hu,hT,hlo,hhi⟩,hs⟩
    · rintro ⟨a,p,t,u,hP,hs⟩
      exact ⟨a,p,t,u,hP.1,hP.2.1,hP.2.2.1,hP.2.2.2.1,hP.2.2.2.2,hs⟩
  rw [he]
  refine MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun p => MeasurableSet.iUnion fun t =>
    MeasurableSet.iUnion fun u => MeasurableSet.iUnion fun _ => ?_
  have hm : Measurable (fun ω : Site N → ℝᵒᵈ => Seg.env a ω) :=
    Measurable.of_eval fun _ => measurable_pi_apply _
  have h1 := (measurable_prefixScore p b d (Seg.len a)).comp hm
  have h2 := (measurable_prefixScore p b d 0).comp hm
  exact measurableSet_lt measurable_const (((h1.sub h2).div_const A).add measurable_const)

def normalizedTerminalStrip (N T : ℕ) (μ : Measure ℝᵒᵈ) (b d K κ x0 z : ℝ) :
    Set (Site N → ℝᵒᵈ) :=
  let v := (preferredPos T μ b d:ℝ)/T
  let W := timeWidth T μ b d K
  let A := timeScale T μ b d
  {ω | ∃ a : Segment N, ∃ p : Path (Seg.len a) ⟨Seg.disp a,by have := Seg.dispBound a;omega⟩,
    ∃ t u : ℕ, t≤Seg.len a ∧ u≤Seg.len a ∧ Seg.endTime a≤T ∧
      x0≤Seg.pathMoving a p v (Seg.len a) ∧ Seg.pathMoving a p v (Seg.len a)≤x0+W ∧
      z<(prefixScore (Seg.env a ω) b d p (Seg.len a)-prefixScore (Seg.env a ω) b d p 0)/A+
        κ*|Seg.pathMoving a p v t-Seg.pathMoving a p v u|/W}

/-- Full terminal-window to start-window comparison. The only loss
in normalized score is ≤1, since the same path is reversed with an
exact endpoint correction and A≥1. No independent-copy assumption. -/
theorem normalizedTerminal_to_start (N T : ℕ) (hTN : T≤N) (μ : Measure ℝᵒᵈ) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ w ∂μ,0≤OrderDual.ofDual w ∧ OrderDual.ofDual w≤1)
    (b d K κ x0 z : ℝ) (hx0 : (T:ℝ)≤x0)
    (hvel : 0≤(preferredPos T μ b d:ℝ)/T) :
    (Measure.infinitePi (fun _ : Site N => μ)).real (normalizedTerminalStrip N T μ b d K κ x0 z)≤
      (Measure.infinitePi (fun _ : Site N => μ)).real
        (normalizedStartStrip N T μ b d K κ ((N:ℝ)-(preferredPos T μ b d:ℝ)/T*T-(x0+timeWidth T μ b d K)) (z-1)) := by
  let M := Measure.infinitePi (fun _ : Site N => μ)
  let v := (preferredPos T μ b d:ℝ)/T
  let W := timeWidth T μ b d K
  let A := timeScale T μ b d
  let x1 := (N:ℝ)-v*T-(x0+W)
  let F := normalizedStartStrip N T μ b d K κ x1 (z-1)
  let G : Set (Site N → ℝᵒᵈ) := {ω | ∀ w,0≤OrderDual.ofDual (ω w) ∧ OrderDual.ofDual (ω w)≤1}
  let reflect (ω : Site N → ℝᵒᵈ) (w : Site N) := ω (stripReflect N T hTN w)
  have hG : ∀ᵐ x ∂M,x∈G := ae_all_iff.mpr fun w =>
    (measurePreserving_eval_infinitePi (fun _ : Site N => μ) w).quasiMeasurePreserving.ae hμ
  have hzero : M.real Gᶜ=0 := by
    have he : M Gᶜ=0 := ae_iff.mp hG
    rw [measureReal_def,he,ENNReal.toReal_zero]
  have hA : 1≤A := timeScale_ge_one T μ b d
  have hApos : 0<A := by linarith
  have hsub : normalizedTerminalStrip N T μ b d K κ x0 z⊆reflect ⁻¹' F∪Gᶜ := by
    intro ω hω
    by_cases hg : ω∈G
    · apply Or.inl
      obtain ⟨a,p,t,u,ht,hu,ha,hxlo,hxhi,hex⟩ := hω
      have hpx : (vertex p (Seg.len a)).2.val=Seg.disp a := by
        have he : time (Seg.len a) (Seg.len a)=Fin.last (Seg.len a) := Fin.ext (time_val le_rfl)
        simp [vertex,he,p.property.2.1]
      change x0≤Seg.pathMoving a p v (Seg.len a) at hxlo
      change Seg.pathMoving a p v (Seg.len a)≤x0+W at hxhi
      have hnon : 0≤v*((Seg.startTime a:ℝ)+Seg.len a) := mul_nonneg hvel (by positivity)
      have hx : Seg.len a≤Seg.endPos a := by
        have hh : (T:ℝ)≤Seg.endPos a := by
          unfold Seg.pathMoving at hxlo
          rw [hpx] at hxlo
          unfold Seg.endPos
          push_cast
          linarith only [hxlo,hx0,hnon]
        have hh' : T≤Seg.endPos a := by exact_mod_cast hh
        unfold Seg.endTime at ha
        omega
      let a' := Seg.reverse T a hTN ha hx
      let p' := reversePath p
      let t' := Seg.len a-t
      let u' := Seg.len a-u
      have hlen : Seg.len a'=Seg.len a := rfl
      have htime : Seg.endTime a'≤T := by
        change T-Seg.endTime a+Seg.len a≤T
        unfold Seg.endTime at *
        omega
      have hm0 := Seg.reverse_moving T a hTN ha hx p v 0 (Nat.zero_le _)
      rw [Nat.sub_zero] at hm0
      have hmt := Seg.reverse_moving T a hTN ha hx p v t' (Nat.sub_le _ _)
      have hmu := Seg.reverse_moving T a hTN ha hx p v u' (Nat.sub_le _ _)
      have het : Seg.len a-t'=t := by dsimp [t'];omega
      have heu : Seg.len a-u'=u := by dsimp [u'];omega
      rw [het] at hmt
      rw [heu] at hmu
      change Seg.pathMoving a' p' v t'=(N:ℝ)-v*T-Seg.pathMoving a p v t at hmt
      change Seg.pathMoving a' p' v u'=(N:ℝ)-v*T-Seg.pathMoving a p v u at hmu
      change Seg.pathMoving a' p' v 0=(N:ℝ)-v*T-Seg.pathMoving a p v (Seg.len a) at hm0
      have hscore := Seg.reverse_score T a hTN ha hx p ω b d
      change prefixScore (Seg.env a ω) b d p (Seg.len a) =
        prefixScore (Seg.env a' (reflect ω)) b d p' (Seg.len a) +
        OrderDual.ofDual (Seg.env a ω (vertex p (Seg.len a)))-OrderDual.ofDual (Seg.env a ω (vertex p 0)) at hscore
      have hweights1 := (hg (translateSite N (Seg.startTime a) (Seg.startPos a) (Seg.len a)
        (Seg.timeBound a) (Seg.spaceBound a) (vertex p (Seg.len a)))).2
      have hweights2 := (hg (translateSite N (Seg.startTime a) (Seg.startPos a) (Seg.len a)
        (Seg.timeBound a) (Seg.spaceBound a) (vertex p 0))).1
      change OrderDual.ofDual (Seg.env a ω (vertex p (Seg.len a)))≤1 at hweights1
      change 0≤OrderDual.ofDual (Seg.env a ω (vertex p 0)) at hweights2
      let S := prefixScore (Seg.env a ω) b d p (Seg.len a)
      let S' := prefixScore (Seg.env a' (reflect ω)) b d p' (Seg.len a)
      have hs : S-1≤S' := by change S=S'+_ - _ at hscore;linarith only [hscore,hweights1,hweights2]
      have hs' : S/A-1≤S'/A := by
        apply (le_div_iff₀ hApos).mpr
        rw [sub_mul,div_mul_cancel₀ _ hApos.ne',one_mul]
        linarith only [hs,hA]
      let D := |Seg.pathMoving a p v t-Seg.pathMoving a p v u|
      have hd : |Seg.pathMoving a' p' v t'-Seg.pathMoving a' p' v u'|=D := by
        rw [hmt,hmu]
        unfold D
        rw [show (N:ℝ)-v*T-Seg.pathMoving a p v t-((N:ℝ)-v*T-Seg.pathMoving a p v u)=
          -(Seg.pathMoving a p v t-Seg.pathMoving a p v u) by ring,abs_neg]
      refine ⟨a',p',t',u',by rw [hlen];exact Nat.sub_le ..,by rw [hlen];exact Nat.sub_le ..,htime,?_,?_,?_⟩
      · change x1≤Seg.pathMoving a' p' v 0
        rw [hm0];unfold x1;linarith only [hxhi]
      · change Seg.pathMoving a' p' v 0≤x1+W
        rw [hm0];unfold x1;linarith only [hxlo]
      · rw [prefix_zero,sub_zero] at hex
        change z<S/A+κ*D/W at hex
        change z-1<(S'-prefixScore (Seg.env a' (reflect ω)) b d p' 0)/A+
          κ*|Seg.pathMoving a' p' v t'-Seg.pathMoving a' p' v u'|/W
        have hzero' : prefixScore (Seg.env a' (reflect ω)) b d p' 0=0 :=
          @prefix_zero (Seg.len a) _ (Seg.env a' (reflect ω)) b d p'
        rw [hzero',sub_zero,hd]
        linarith only [hex,hs']
    · exact Or.inr hg
  have hp := (measureReal_mono (μ := M) hsub).trans (measureReal_union_le ..)
  rw [hzero,add_zero] at hp
  rw [(stripReflect_law N T hTN μ).measureReal_preimage (normalizedStartStrip_measurable N T μ b d K κ x1 (z-1)).nullMeasurableSet] at hp
  exact hp

#print axioms normalizedTerminal_to_start
end KpzJumpAudit.FiniteLPP
