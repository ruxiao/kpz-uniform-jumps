import JumpSegmentForward

noncomputable section
open MeasureTheory Set
namespace KpzJumpAudit.FiniteLPP

def Seg.prepend {N : ℕ} (a : Segment N) (z : Fin (Seg.startTime a+1))
    (hx : z.val≤Seg.startPos a) (hN : Seg.startPos a-z.val+Seg.startTime a+Seg.len a≤N) : Segment N :=
  Seg.make N 0 (Seg.startPos a-z.val) (Seg.startTime a+Seg.len a) (z.val+Seg.disp a)
    (by have := Seg.timeBound a;omega) (by omega) (by have := Seg.dispBound a;omega)

def Seg.prefix {N : ℕ} (a : Segment N) (z : Fin (Seg.startTime a+1))
    (hx : z.val≤Seg.startPos a) (hN : Seg.startPos a-z.val+Seg.startTime a+Seg.len a≤N) : Segment N :=
  Seg.make N 0 (Seg.startPos a-z.val) (Seg.startTime a) z.val
    (by have := Seg.timeBound a;omega) (by omega) (by omega)

theorem Seg.prepend_score_ge {N : ℕ} (a : Segment N) (z : Fin (Seg.startTime a+1))
    (hx : z.val≤Seg.startPos a) (hN : Seg.startPos a-z.val+Seg.startTime a+Seg.len a≤N)
    (ω : Site N → ℝᵒᵈ) (b d : ℝ) :
    Seg.score (Seg.prefix a z hx hN) ω b d+Seg.score a ω b d ≤
      Seg.score (Seg.prepend a z hx hN) ω b d := by
  have H := translated_concat_endpoint_ge N 0 (Seg.startPos a-z.val) (Seg.startTime a) (Seg.len a)
    (by have := Seg.timeBound a;omega) (by omega) z
    (⟨Seg.disp a,by have := Seg.dispBound a;omega⟩ : Fin (Seg.len a+1)) ω b d
  have henv : (fun v : Site (Seg.len a) => ω (translateSite N (0+Seg.startTime a)
      (Seg.startPos a-z.val+z.val) (Seg.len a) (by have := Seg.timeBound a;omega) (by have := Seg.spaceBound a;omega) v)) =
      Seg.env a ω := by
    funext v
    unfold Seg.env
    congr 1
    apply Prod.ext <;> apply Fin.ext <;> simp [translateSite,Nat.sub_add_cancel hx]
  rw [henv] at H
  exact H

def reverseCutLayer {N : ℕ} (j : (Cut N)ᵒᵈ) : ℕ := N-cutLayer (OrderDual.ofDual j)

theorem reverseCutLayer_mono {N : ℕ} : Monotone (reverseCutLayer (N := N)) := by
  intro a b hab
  have h := cutLayer_mono (show OrderDual.ofDual b≤OrderDual.ofDual a from hab)
  exact Nat.sub_le_sub_left h N

def backwardP (N : ℕ) (μ : Measure ℝᵒᵈ) (b d : ℝ) (P : Segment N → Prop)
    (a' : Segment N) : Prop :=
  ∃ a : Segment N, ∃ hx : preferredPos (Seg.startTime a) μ b d≤Seg.startPos a,
    ∃ hN : Seg.startPos a-preferredPos (Seg.startTime a) μ b d+Seg.startTime a+Seg.len a≤N,
      P a ∧ a'=Seg.prepend a (preferredY (Seg.startTime a) μ b d) hx hN

/-- Backward stopping reads strictly later arrivals, including none of
the possible prefix. The latest admissible start can therefore be
extended to the first layer at cost at most 2A with probability ≥1/2. -/
theorem backward_extend_probability (N T : ℕ) (hT : T≤N) (μ : Measure ℝᵒᵈ)
    [IsProbabilityMeasure μ] (hμ : ∀ᵐ w ∂μ, 0≤OrderDual.ofDual w ∧ OrderDual.ofDual w≤1)
    (b d H : ℝ) (P : Segment N → Prop)
    (hP : ∀ a, P a → Seg.endTime a≤T ∧ preferredPos (Seg.startTime a) μ b d≤Seg.startPos a ∧
      Seg.startPos a-preferredPos (Seg.startTime a) μ b d+Seg.startTime a+Seg.len a≤N) :
    (Measure.infinitePi (fun _ : Site N => μ)).real (segEvent N P b d H)/2 ≤
      (Measure.infinitePi (fun _ : Site N => μ)).real
        (segEvent N (backwardP N μ b d P) b d (H-2*timeScale T μ b d)) := by
  classical
  let M := Measure.infinitePi (fun _ : Site N => μ)
  let A := timeScale T μ b d
  let t (j : (Cut N)ᵒᵈ) := cutLayer (OrderDual.ofDual j)
  let p (j : (Cut N)ᵒᵈ) := (ofLex (OrderDual.ofDual j)).2.val
  let startP (j : (Cut N)ᵒᵈ) (a : Segment N) := P a ∧ Seg.startTime a=t j ∧ Seg.startPos a=p j
  let E (j : (Cut N)ᵒᵈ) := segEvent N (startP j) b d H
  let valid (j : (Cut N)ᵒᵈ) := t j≤T ∧ preferredPos (t j) μ b d≤p j ∧
    p j-preferredPos (t j) μ b d+t j≤N
  let pre (j : (Cut N)ᵒᵈ) (hj : valid j) : Segment N :=
    Seg.make N 0 (p j-preferredPos (t j) μ b d) (t j) (preferredPos (t j) μ b d)
      (by have := hj.1;omega) hj.2.2 (preferredPos_le _ μ b d)
  let B (j : (Cut N)ᵒᵈ) : Set (Site N → ℝᵒᵈ) :=
    if hj : valid j then {x | -(2*A)≤Seg.score (pre j hj) x b d} else univ
  let F := segEvent N (backwardP N μ b d P) b d (H-2*A)
  let revTime (v : Site N) := N+1-layer v
  have hmE j : MeasurableSet (E j) := segEvent_measurable N _ b d H
  have hmB j : MeasurableSet (B j) := by
    by_cases hj : valid j
    · simp only [B,dif_pos hj]
      exact measurableSet_le measurable_const (Seg.score_measurable _ b d)
    · simp [B,hj]
  have hreadE (j : (Cut N)ᵒᵈ) (x x' : Site N → ℝᵒᵈ)
      (he : EqOn x x' {v | revTime v ≤ reverseCutLayer j}) : x∈E j ↔ x'∈E j := by
    change (∃ a : Segment N, startP j a ∧ H≤Seg.score a x b d) ↔ _
    apply exists_congr
    intro a
    by_cases ha : startP j a
    · have hscore := Seg.score_read a b d (ω := x) (ω' := x') (fun v hv => he (by
        change N+1-layer v≤N-t j
        have hh := hv.1
        rw [ha.2.1] at hh
        have hly : layer v≤N := Nat.le_of_lt_succ v.1.isLt
        omega))
      simp [ha,hscore]
    · simp [ha]
  have hreadB (j : (Cut N)ᵒᵈ) (x x' : Site N → ℝᵒᵈ)
      (he : EqOn x x' {v | reverseCutLayer j < revTime v}) : x∈B j ↔ x'∈B j := by
    by_cases hj : valid j
    · simp only [B,dif_pos hj,mem_setOf_eq]
      have hscore := Seg.score_read (pre j hj) b d (ω := x) (ω' := x') (fun v hv => he (by
        change N-t j<N+1-layer v
        have hh : layer v≤t j := by simpa [pre,Seg.endTime,Seg.startTime,Seg.len,Seg.make] using hv.2
        have ht : t j≤N := Nat.le_of_lt_succ (ofLex (OrderDual.ofDual j)).1.isLt
        omega))
      rw [hscore]
    · simp [B,hj]
  have hA : 0<A := (by norm_num : (0:ℝ)<1).trans_le (timeScale_ge_one T μ b d)
  have hB (j : (Cut N)ᵒᵈ) : (1/2:ℝ)≤M.real (B j) := by
    by_cases hj : valid j
    · let k := t j
      have hk : k≤T := hj.1
      have hmean : endpointNegMean k (preferredY k μ b d) μ b d≤A := by
        have hh := preferred_le_timeScale_sub T k hk μ b d
        exact (preferredY_spec k μ b d).le.trans (hh.trans (by linarith))
      let U : Set (Site k → ℝᵒᵈ) := {x | -(2*A)≤endpointScore (preferredY k μ b d) x b d}
      have hmU : MeasurableSet U := measurableSet_le measurable_const (endpoint_score_measurable _ b d)
      have he : B j=(Seg.env (pre j hj)) ⁻¹' U := by
        ext x
        simp only [B,dif_pos hj,mem_setOf_eq,mem_preimage,U]
        rfl
      rw [he,(Seg.env_law (pre j hj) μ).measureReal_preimage hmU.nullMeasurableSet]
      exact preferred_half_of_mean (preferredY k μ b d) μ hμ b d A hA hmean
    · rw [show B j=univ by simp [B,hj],probReal_univ]
      norm_num
  have hsplice (j : (Cut N)ᵒᵈ) : firstEvent E j ∩ B j ⊆ F := by
    rintro x ⟨hx,hb⟩
    obtain ⟨a,ha,hscore⟩ := hx.1
    obtain ⟨hpa,htj,hxj⟩ := ha
    obtain ⟨hlt,hx',hN⟩ := hP a hpa
    have hj : valid j := by
      refine ⟨by rw [← htj];unfold Seg.endTime at hlt;omega,by rwa [← htj,← hxj],?_⟩
      rw [← htj,← hxj]
      omega
    let z := preferredY (Seg.startTime a) μ b d
    let a' := Seg.prepend a z hx' hN
    have hpre : Seg.prefix a z hx' hN=pre j hj := by
      apply Subtype.ext
      apply Prod.ext
      · rfl
      · apply Prod.ext
        · apply Fin.ext
          change Seg.startPos a-preferredPos (Seg.startTime a) μ b d=p j-preferredPos (t j) μ b d
          rw [htj,hxj]
        · apply Prod.ext
          · apply Fin.ext
            exact htj
          · apply Fin.ext
            change preferredPos (Seg.startTime a) μ b d=preferredPos (t j) μ b d
            rw [htj]
    have hb' : -(2*A)≤Seg.score (Seg.prefix a z hx' hN) x b d := by
      rw [hpre]
      simpa [B,hj] using hb
    have hcat := Seg.prepend_score_ge a z hx' hN x b d
    refine ⟨a',⟨a,hx',hN,hpa,rfl⟩,?_⟩
    linarith only [hscore,hb',hcat]
  have hprob := first_choice_bound (fun _ : Site N => μ) (OrderDual.toDual (0:ℝ)) revTime reverseCutLayer
    reverseCutLayer_mono E B F (1/2) hmE hmB hreadE hreadB hB hsplice
  have he : (⋃ j, E j) = segEvent N P b d H := by
    ext x
    rw [mem_iUnion]
    constructor
    · rintro ⟨j,a,ha,hs⟩
      exact ⟨a,ha.1,hs⟩
    · rintro ⟨a,ha,hs⟩
      let j : (Cut N)ᵒᵈ := OrderDual.toDual (toLex (⟨Seg.startTime a,by have := Seg.timeBound a;omega⟩,
        ⟨Seg.startPos a,by have := Seg.spaceBound a;omega⟩))
      exact ⟨j,a,⟨ha,rfl,rfl⟩,hs⟩
  rw [he] at hprob
  linarith only [hprob]

#print axioms Seg.prepend_score_ge
#print axioms backward_extend_probability
end KpzJumpAudit.FiniteLPP
