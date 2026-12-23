import JumpSegment
import JumpWidth

noncomputable section
open MeasureTheory Set
namespace KpzJumpAudit.FiniteLPP

def segEvent (N : ℕ) (P : Segment N → Prop) (b d H : ℝ) : Set (Site N → ℝᵒᵈ) :=
  {x | ∃ a : Segment N, P a ∧ H≤Seg.score a x b d}

theorem segEvent_measurable (N : ℕ) (P : Segment N → Prop) (b d H : ℝ) :
    MeasurableSet (segEvent N P b d H) := by
  have he : segEvent N P b d H = ⋃ a : Segment N, ⋃ (_ : P a),
    {x | H≤Seg.score a x b d} := by ext x; simp [segEvent]
  rw [he]
  exact MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun _ =>
    measurableSet_le measurable_const (Seg.score_measurable a b d)

def Seg.condition {N : ℕ} (T : ℕ) (a : Segment N) : Prop :=
  Seg.endTime a≤T ∧ Seg.startPos a+(T-Seg.startTime a)≤N

def forwardP (N T : ℕ) (μ : Measure ℝᵒᵈ) (b d : ℝ) (P : Segment N → Prop)
    (a' : Segment N) : Prop :=
  ∃ a : Segment N, ∃ h : Seg.endTime a≤T, ∃ hx : Seg.startPos a+Seg.len a+(T-Seg.endTime a)≤N,
    ∃ ht : Seg.endTime a+(T-Seg.endTime a)≤N, P a ∧
      a'=Seg.extend a (T-Seg.endTime a) (preferredY (T-Seg.endTime a) μ b d) ht hx

/-- A segment event can be extended adaptively to the final layer.
Choose earliest ending site, reveal only previous arrivals, and
attach an actual independent preferred endpoint path. All thresholds
lose only 2A, with probability factor at most two. -/
theorem forward_extend_probability (N T : ℕ) (hT : T≤N) (μ : Measure ℝᵒᵈ)
    [IsProbabilityMeasure μ] (hμ : ∀ᵐ w ∂μ, 0≤OrderDual.ofDual w ∧ OrderDual.ofDual w≤1)
    (b d H : ℝ) (P : Segment N → Prop) (hP : ∀ a, P a → Seg.condition T a) :
    (Measure.infinitePi (fun _ : Site N => μ)).real (segEvent N P b d H)/2 ≤
      (Measure.infinitePi (fun _ : Site N => μ)).real
        (segEvent N (forwardP N T μ b d P) b d (H-2*timeScale T μ b d)) := by
  classical
  let M := Measure.infinitePi (fun _ : Site N => μ)
  let A := timeScale T μ b d
  let endP (j : Cut N) (a : Segment N) := P a ∧
    Seg.endTime a=cutLayer j ∧ Seg.endPos a=(ofLex j).2.val
  let E (j : Cut N) := segEvent N (endP j) b d H
  let valid (j : Cut N) := cutLayer j≤T ∧ (ofLex j).2.val+(T-cutLayer j)≤N
  let tail (j : Cut N) (hj : valid j) : Segment N :=
    Seg.make N (cutLayer j) (ofLex j).2.val (T-cutLayer j)
      (preferredPos (T-cutLayer j) μ b d) (by have := hj.1;omega) hj.2
      (preferredPos_le _ μ b d)
  let B (j : Cut N) : Set (Site N → ℝᵒᵈ) :=
    if hj : valid j then {x | -(2*A)≤Seg.score (tail j hj) x b d} else univ
  let F := segEvent N (forwardP N T μ b d P) b d (H-2*A)
  have hmE j : MeasurableSet (E j) := segEvent_measurable N _ b d H
  have hmB j : MeasurableSet (B j) := by
    by_cases hj : valid j
    · simp only [B,dif_pos hj]
      exact measurableSet_le measurable_const (Seg.score_measurable _ b d)
    · simp [B,hj]
  have hreadE (j : Cut N) (x x' : Site N → ℝᵒᵈ)
      (he : EqOn x x' {v | layer v ≤ cutLayer j}) : x∈E j ↔ x'∈E j := by
    change (∃ a : Segment N, endP j a ∧ H≤Seg.score a x b d) ↔ _
    apply exists_congr
    intro a
    by_cases ha : endP j a
    · have hscore := Seg.score_read a b d (ω := x) (ω' := x') (fun v hv => he (by
        have hv' := hv.2
        rw [ha.2.1] at hv'
        exact hv'))
      simp [ha,hscore]
    · simp [ha]
  have hreadB (j : Cut N) (x x' : Site N → ℝᵒᵈ)
      (he : EqOn x x' {v | cutLayer j < layer v}) : x∈B j ↔ x'∈B j := by
    by_cases hj : valid j
    · simp only [B,dif_pos hj,mem_setOf_eq]
      have hscore := Seg.score_read (tail j hj) b d (ω := x) (ω' := x') (fun v hv => he hv.1)
      rw [hscore]
    · simp [B,hj]
  have hA : 0<A := (by norm_num : (0:ℝ)<1).trans_le (timeScale_ge_one T μ b d)
  have hB (j : Cut N) : (1/2:ℝ)≤M.real (B j) := by
    by_cases hj : valid j
    · let k := T-cutLayer j
      have hk : k≤T := Nat.sub_le ..
      have hmean : endpointNegMean k (preferredY k μ b d) μ b d≤A := by
        have hh := preferred_le_timeScale_sub T k hk μ b d
        exact (preferredY_spec k μ b d).le.trans (hh.trans (by linarith))
      let U : Set (Site k → ℝᵒᵈ) := {x | -(2*A)≤endpointScore (preferredY k μ b d) x b d}
      have hmU : MeasurableSet U := measurableSet_le measurable_const (endpoint_score_measurable _ b d)
      have he : B j=(Seg.env (tail j hj)) ⁻¹' U := by
        ext x
        simp only [B,dif_pos hj,mem_setOf_eq,mem_preimage,U]
        rfl
      rw [he,(Seg.env_law (tail j hj) μ).measureReal_preimage hmU.nullMeasurableSet]
      exact preferred_half_of_mean (preferredY k μ b d) μ hμ b d A hA hmean
    · rw [show B j=univ by simp [B,hj],probReal_univ]
      norm_num
  have hsplice (j : Cut N) : firstEvent E j ∩ B j ⊆ F := by
    rintro x ⟨hx,hb⟩
    obtain ⟨a,ha,hscore⟩ := hx.1
    obtain ⟨hpa,htj,hxj⟩ := ha
    have hcond := hP a hpa
    have hlt : Seg.endTime a≤T := hcond.1
    have ht : Seg.endTime a+(T-Seg.endTime a)≤N := by omega
    have hx' : Seg.startPos a+Seg.len a+(T-Seg.endTime a)≤N := by
      have hh := hcond.2
      unfold Seg.endTime at *
      omega
    have hj : valid j := by
      refine ⟨by rwa [← htj],?_⟩
      rw [← hxj,← htj]
      unfold Seg.endPos
      have h := Seg.dispBound a
      omega
    let k := T-Seg.endTime a
    let z := preferredY k μ b d
    let a' := Seg.extend a k z ht hx'
    have htail : Seg.suffix a k z ht hx'=tail j hj := by
      apply Subtype.ext
      apply Prod.ext
      · apply Fin.ext
        exact htj
      · apply Prod.ext
        · apply Fin.ext
          exact hxj
        · apply Prod.ext
          · apply Fin.ext
            change T-Seg.endTime a=T-cutLayer j
            rw [htj]
          · apply Fin.ext
            change preferredPos (T-Seg.endTime a) μ b d=preferredPos (T-cutLayer j) μ b d
            rw [htj]
    have hb' : -(2*A)≤Seg.score (Seg.suffix a k z ht hx') x b d := by
      rw [htail]
      simpa [B,hj] using hb
    have hcat := Seg.extend_score_ge a k z ht hx' x b d
    refine ⟨a',⟨a,hlt,hx',ht,hpa,rfl⟩,?_⟩
    linarith only [hscore,hb',hcat]
  have hprob := first_choice_bound (fun _ : Site N => μ) (OrderDual.toDual (0:ℝ)) layer cutLayer
    cutLayer_mono E B F (1/2) hmE hmB hreadE hreadB hB hsplice
  have he : (⋃ j, E j) = segEvent N P b d H := by
    ext x
    rw [mem_iUnion]
    constructor
    · rintro ⟨j,a,ha,hs⟩
      exact ⟨a,ha.1,hs⟩
    · rintro ⟨a,ha,hs⟩
      let j : Cut N := toLex (⟨Seg.endTime a,Nat.lt_succ_of_le (Seg.timeBound a)⟩,
        ⟨Seg.endPos a,by have := Seg.spaceBound a;have := Seg.dispBound a;unfold Seg.endPos;omega⟩)
      exact ⟨j,a,⟨ha,rfl,rfl⟩,hs⟩
  rw [he] at hprob
  linarith only [hprob]

#print axioms forward_extend_probability
end KpzJumpAudit.FiniteLPP
