import JumpSegJoin
import JumpMiddleSelection
import JumpSegAttachmentMoment

noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace KpzJumpAudit.FiniteLPP

/-- The common loss of finitely many actual middle segments, each of
which can be joined to the same fixed outer endpoints by two mean-band
segments. All scores are from the same iid environment. -/
theorem middle_actual_loss {N : ℕ} {J : Type*} [Fintype J] [LinearOrder J]
    (μ : Measure ℝᵒᵈ) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ w ∂μ,0≤OrderDual.ofDual w ∧ OrderDual.ofDual w≤1)
    (b d K A p ε : ℝ) (u m : ℕ) (f : Segment N) (L M R : J → Segment N)
    (hA : 0<A) (he : 0≤ε)
    (hfree : freeMean u μ b d≤0)
    (hε : 2*(K+1)*timeScale u μ b d≤ε*(A/8))
    (ht : Seg.len f=u+m+u)
    (hL : ∀ j, Seg.startTime (L j)=Seg.startTime f ∧ Seg.startPos (L j)=Seg.startPos f ∧
      Seg.len (L j)=u ∧ Seg.disp (L j)∈timeBand u μ b d K)
    (hM : ∀ j, Seg.startTime (M j)=Seg.endTime (L j) ∧
      Seg.startPos (M j)=Seg.endPos (L j) ∧ Seg.len (M j)=m)
    (hR : ∀ j, Seg.startTime (R j)=Seg.endTime (M j) ∧
      Seg.startPos (R j)=Seg.endPos (M j) ∧ Seg.len (R j)=u ∧
      Seg.disp (R j)∈timeBand u μ b d K ∧ Seg.endPos (R j)=Seg.endPos f)
    (hp : p≤(Measure.infinitePi (fun _ : Site N => μ)).real {ω | Seg.score f ω b d < -A/4}) :
    p-ε≤(Measure.infinitePi (fun _ : Site N => μ)).real {ω | ∀ j, Seg.score (M j) ω b d < -A/8} := by
  let P := Measure.infinitePi (fun _ : Site N => μ)
  let s := Seg.startTime f
  let S : Set (Site N) := {v | s+u<layer v ∧ layer v≤s+u+m}
  let T : Set (Site N) := Sᶜ
  let E := fun j => {ω : Site N → ℝᵒᵈ | -A/8≤Seg.score (M j) ω b d}
  let B := fun j => {ω : Site N → ℝᵒᵈ | max 0 (-Seg.score (L j) ω b d)+
    max 0 (-Seg.score (R j) ω b d)≤A/8}
  let F : Set (Site N → ℝᵒᵈ) := {ω | Seg.score f ω b d < -A/4}
  have hst (j : J) : Seg.startTime (M j)=s+u := by
    rw [(hM j).1,Seg.endTime,(hL j).1,(hL j).2.2.1]
  have hen (j : J) : Seg.endTime (M j)=s+u+m := by
    rw [Seg.endTime,hst j,(hM j).2.2]
  have hmE j : MeasurableSet (E j) := measurableSet_le measurable_const (Seg.score_measurable _ b d)
  have hmB j : MeasurableSet (B j) := measurableSet_le
    ((measurable_const.max (Seg.score_measurable (L j) b d).neg).add
     (measurable_const.max (Seg.score_measurable (R j) b d).neg)) measurable_const
  have hmF : MeasurableSet F := measurableSet_lt (Seg.score_measurable f b d) measurable_const
  have hrE (j : J) (x y : Site N → ℝᵒᵈ) (H : EqOn x y S) : x∈E j ↔ y∈E j := by
    have hread := Seg.score_read (M j) b d (ω:=x) (ω':=y) (by
      intro v hv
      apply H
      change Seg.startTime (M j)<layer v ∧ layer v≤Seg.endTime (M j) at hv
      rwa [hst j,hen j] at hv)
    change (-A/8≤Seg.score (M j) x b d) ↔ (-A/8≤Seg.score (M j) y b d)
    rw [hread]
  have hrB (j : J) (x y : Site N → ℝᵒᵈ) (H : EqOn x y T) : x∈B j ↔ y∈B j := by
    have hl := Seg.score_read (L j) b d (ω:=x) (ω':=y) (by
      intro v hv
      apply H
      have hv' := hv.2
      rw [Seg.endTime,(hL j).1,(hL j).2.2.1] at hv'
      change ¬ (s+u<layer v ∧ layer v≤s+u+m)
      exact fun h => (not_lt_of_ge hv') h.1)
    have hr := Seg.score_read (R j) b d (ω:=x) (ω':=y) (by
      intro v hv
      apply H
      have hv' := hv.1
      rw [(hR j).1,hen j] at hv'
      change ¬ (s+u<layer v ∧ layer v≤s+u+m)
      exact fun h => (not_lt_of_ge h.2) hv')
    change (max 0 (-Seg.score (L j) x b d)+max 0 (-Seg.score (R j) x b d)≤A/8) ↔ _
    rw [hl,hr]
    rfl
  have hgood j : 1-ε≤P.real (B j) :=
    Seg.attachment_good (L j) (R j) μ hμ b d K A ε u hA
      (hL j).2.2.1 (hR j).2.2.1 hfree (hL j).2.2.2 (hR j).2.2.2.1 hε
  have hsplice (j : J) : firstEvent E j ∩ B j⊆Fᶜ := by
    rintro ω ⟨hw,hb⟩
    have hMscore : -A/8≤Seg.score (M j) ω b d := hw.1
    have hAtt : max 0 (-Seg.score (L j) ω b d)+max 0 (-Seg.score (R j) ω b d)≤A/8 := hb
    have hfl : Seg.len f=Seg.len (L j)+Seg.len (M j)+Seg.len (R j) := by
      rw [(hL j).2.2.1,(hM j).2.2,(hR j).2.2.1,ht]
    have hfd : Seg.disp f=Seg.disp (L j)+Seg.disp (M j)+Seg.disp (R j) := by
      have h1 := (hL j).2.1
      have h2 := (hM j).2.1
      have h3 := (hR j).2.1
      have h4 := (hR j).2.2.2.2
      unfold Seg.endPos at h2 h3 h4
      omega
    have H := Seg.three_concat_ge (L j) (M j) (R j) f
      (hM j).1.symm (hM j).2.1.symm (hR j).1.symm (hR j).2.1.symm
      (hL j).1.symm (hL j).2.1.symm hfl hfd ω b d
    change ¬ (Seg.score f ω b d < -A/4)
    have h₁ := le_max_right 0 (-Seg.score (L j) ω b d)
    have h₂ := le_max_right 0 (-Seg.score (R j) ω b d)
    linarith only [hMscore,hAtt,H,h₁,h₂]
  have H := middle_common_loss (fun _ : Site N => μ) (OrderDual.toDual (0:ℝ)) S T
    disjoint_compl_right E B F p ε hmE hmB hmF hrE hrB he hgood hp hsplice
  have hset : (⋃ j,E j)ᶜ={ω | ∀ j,Seg.score (M j) ω b d < -A/8} := by
    ext ω
    simp [E,not_le]
  rwa [hset] at H

#print axioms middle_actual_loss
end KpzJumpAudit.FiniteLPP
