import JumpActualPacking

noncomputable section
open MeasureTheory Set LPP.Shape
namespace KpzJumpAudit.FiniteLPP

/-- Actual finite-square strip score/diameter excess, with the
deterministic padding and initial moving-cell restrictions made
explicit. All segments, paths and times are selected adaptively. -/
def paddedStripExcess (N T q : ℕ) (μ : Measure ℝᵒᵈ) (b d K η : ℝ) (base : ℤ) (L0 : ℕ) :
    Set (Site N → ℝᵒᵈ) :=
  let v := (preferredPos T μ b d:ℝ)/T
  let W := timeWidth T μ b d K
  let R := 8*(q:ℝ)*W
  let H := η*timeScale T μ b d
  {ω | ∃ a : Segment N, ∃ p : Path (Seg.len a) ⟨Seg.disp a,by have := Seg.dispBound a;omega⟩,
    ∃ t u : ℕ, t≤Seg.len a ∧ u≤Seg.len a ∧ Seg.endTime a≤T ∧
      (∀ i,i≤Seg.len a → T≤Seg.startPos a+(vertex p i).2.val ∧ Seg.startPos a+(vertex p i).2.val+T≤N) ∧
      (∀ i,i≤Seg.len a → cellValid N T q W (cellIndex R (Seg.pathMoving a p v i))) ∧
      (cellIndex R (Seg.pathMoving a p v 0)=base ∨ cellIndex R (Seg.pathMoving a p v 0)=base+1) ∧
      3*H*L0<prefixScore (Seg.env a ω) b d p (Seg.len a)-prefixScore (Seg.env a ω) b d p 0+
        (H/(16*(R+1)))*|Seg.pathMoving a p v t-Seg.pathMoving a p v u|}

theorem paddedStrip_bound (N T q : ℕ) (μ : Measure ℝᵒᵈ) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ w ∂μ,OrderDual.ofDual w≤1) (b d K η : ℝ)
    (base : ℤ) (L0 : ℕ) (hL0 : 0<L0)
    (hR : 1≤8*(q:ℝ)*timeWidth T μ b d K) (hH : 0<η*timeScale T μ b d)
    (hstepH : 1+|b|+|d|≤η*timeScale T μ b d)
    (hvel : 0≤(preferredPos T μ b d:ℝ)/T ∧ (preferredPos T μ b d:ℝ)/T≤1)
    (hprob : ∀ z,(Measure.infinitePi (fun _ : Site N => μ)).real (indexedCellEvent N T q μ b d K η z)≤(1/10^12:ℝ)) :
    (Measure.infinitePi (fun _ : Site N => μ)).real (paddedStripExcess N T q μ b d K η base L0)≤3*(1/100:ℝ)^L0 := by
  let M := Measure.infinitePi (fun _ : Site N => μ)
  let E := indexedCellEvent N T q μ b d K η
  let G : Set (Site N → ℝᵒᵈ) := {x | ∀ w,OrderDual.ofDual (x w)≤1}
  have hG : ∀ᵐ x ∂M,x∈G := by
    apply ae_all_iff.mpr
    intro w
    exact (measurePreserving_eval_infinitePi (fun _ : Site N => μ) w).quasiMeasurePreserving.ae hμ
  have hzero : M.real Gᶜ=0 := by
    have he : M Gᶜ=0 := ae_iff.mp hG
    rw [measureReal_def,he,ENNReal.toReal_zero]
  have hsub : paddedStripExcess N T q μ b d K η base L0⊆packedTail E L0 base ∪ Gᶜ := by
    intro x hx
    by_cases hg : x∈G
    · obtain ⟨a,p,t,u,ht,hu,hT,hpad,hvalid,hbase,hex⟩ := hx
      exact Or.inl (actual_path_packedTail T q μ b d K η a p x base L0 t u hL0 ht hu hT hpad hvalid hbase
        hR hH hstepH hg hvel hex)
    · exact Or.inr hg
  have h := (measureReal_mono (μ := M) hsub).trans (measureReal_union_le ..)
  rw [hzero,add_zero] at h
  exact h.trans (packedTail_probability (fun _ : Site N => μ) E L0 base
    (indexedCell_lower N T q μ b d K η) (indexedCell_measurable N T q μ b d K η) hprob)

#print axioms paddedStrip_bound
end KpzJumpAudit.FiniteLPP
