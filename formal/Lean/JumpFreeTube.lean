import JumpStripExponential

noncomputable section
open MeasureTheory Set
namespace KpzJumpAudit.FiniteLPP

def freePathExcess (T : ℕ) (μ : Measure ℝᵒᵈ) (b d K κ z : ℝ) :
    Set (Site T → ℝᵒᵈ) :=
  let v := (preferredPos T μ b d:ℝ)/T
  let W := timeWidth T μ b d K
  let A := timeScale T μ b d
  {ω | ∃ y : Fin (T+1), ∃ p : Path T y, ∃ t : Fin (T+1),
    z < prefixScore ω b d p T / A +
      κ*|((vertex p t.val).2.val:ℝ)-v*t.val|/W}

theorem measurableSet_freePathExcess (T : ℕ) (μ : Measure ℝᵒᵈ) (b d K κ z : ℝ) :
    MeasurableSet (freePathExcess T μ b d K κ z) := by
  unfold freePathExcess
  dsimp only
  have he : {ω : Site T → ℝᵒᵈ | ∃ y : Fin (T+1), ∃ p : Path T y, ∃ t : Fin (T+1),
      z < prefixScore ω b d p T / timeScale T μ b d +
      κ*|((vertex p t.val).2.val:ℝ)-(preferredPos T μ b d:ℝ)/T*t.val|/timeWidth T μ b d K} =
      ⋃ y : Fin (T+1), ⋃ p : Path T y, ⋃ t : Fin (T+1),
        {ω : Site T → ℝᵒᵈ | z < prefixScore ω b d p T / timeScale T μ b d +
        κ*|((vertex p t.val).2.val:ℝ)-(preferredPos T μ b d:ℝ)/T*t.val|/timeWidth T μ b d K} := by
    ext ω
    simp
  rw [he]
  refine MeasurableSet.iUnion fun y => MeasurableSet.iUnion fun p => MeasurableSet.iUnion fun t => ?_
  exact measurableSet_lt measurable_const
    (((measurable_prefixScore p b d T).div_const _).add measurable_const)

/-- Pull back an actual finite translated start-strip bound to unpadded
free paths, including their path displacement over every arrival time. -/
theorem freePathExcess_le_padded (T N x : ℕ) (μ : Measure ℝᵒᵈ)
    [IsProbabilityMeasure μ] (b d K κ z : ℝ)
    (ht : T ≤ N) (hx : x+T ≤ N) :
    (Measure.infinitePi (fun _ : Site T => μ)).real (freePathExcess T μ b d K κ z) ≤
    (Measure.infinitePi (fun _ : Site N => μ)).real (normalizedStartStrip N T μ b d K κ x z) := by
  let f (ω : Site N → ℝᵒᵈ) (v : Site T) :=
    ω (translateSite N 0 x T (by omega) hx v)
  let M := Measure.infinitePi fun _ : Site N => μ
  let P := Measure.infinitePi fun _ : Site T => μ
  have hf : MeasurePreserving f M P := translated_law μ N 0 x T (by omega) hx
  have hsub : f ⁻¹' freePathExcess T μ b d K κ z ⊆ normalizedStartStrip N T μ b d K κ x z := by
    rintro ω ⟨y,p,t,he⟩
    let a := Seg.make N 0 x T y.val (by omega) hx (Nat.le_of_lt_succ y.isLt)
    have hp0 : (vertex p 0).2.val = 0 := vertex_start_x p
    have hm0 : Seg.pathMoving a p ((preferredPos T μ b d:ℝ)/T) 0 = x := by
      change (x:ℝ)+(vertex p 0).2.val-((preferredPos T μ b d:ℝ)/T)*(0+0)=x
      rw [hp0]
      push_cast
      ring
    refine ⟨a,p,t.val,0,Nat.le_of_lt_succ t.isLt,Nat.zero_le _,by simp [Seg.endTime,Seg.startTime,Seg.len,a,Seg.make],?_,?_,?_⟩
    · rw [hm0]
    · rw [hm0]
      exact le_add_of_nonneg_right (Nat.cast_nonneg _)
    · have hm : Seg.pathMoving a p ((preferredPos T μ b d:ℝ)/T) t.val -
          Seg.pathMoving a p ((preferredPos T μ b d:ℝ)/T) 0 =
          ((vertex p t.val).2.val:ℝ)-(preferredPos T μ b d:ℝ)/T*t.val := by
        rw [hm0]
        change (x:ℝ)+(vertex p t.val).2.val-(preferredPos T μ b d:ℝ)/T*(0+t.val)-x=_
        ring
      change z < (prefixScore (f ω) b d p T-prefixScore (f ω) b d p 0)/timeScale T μ b d+
        κ*|((x:ℝ)+(vertex p t.val).2.val-(preferredPos T μ b d:ℝ)/T*(0+t.val))-
          ((x:ℝ)+(vertex p 0).2.val-(preferredPos T μ b d:ℝ)/T*(0+0))|/timeWidth T μ b d K
      rw [prefix_zero,sub_zero,hp0]
      convert he using 1
      ring_nf
  have hp : M.real (f ⁻¹' freePathExcess T μ b d K κ z) = P.real (freePathExcess T μ b d K κ z) := by
    unfold Measure.real
    rw [hf.measure_preimage (measurableSet_freePathExcess T μ b d K κ z).nullMeasurableSet]
  rw [← hp]
  exact measureReal_mono hsub

#print axioms freePathExcess_le_padded
end KpzJumpAudit.FiniteLPP
