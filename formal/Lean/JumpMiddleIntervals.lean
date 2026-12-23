import JumpMiddleActual
import JumpBandAttachments

noncomputable section
open MeasureTheory Set
namespace KpzJumpAudit.FiniteLPP

/-- Feasible pairs in prescribed finite intervals at the middle cuts. -/
def MidPair (N i j W m : ℕ) :=
  {z : Fin (N+1) × Fin (N+1) //
    i ≤ z.1.val ∧ z.1.val < i+W ∧ j ≤ z.2.val ∧ z.2.val < j+W ∧
    z.1.val ≤ z.2.val ∧ z.2.val ≤ z.1.val+m}
instance (N i j W m : ℕ) : Fintype (MidPair N i j W m) := by
  unfold MidPair
  infer_instance

/-- An interval pair of width W_u has a common negative-score event.
The only probabilistic inputs are the actual one-endpoint loss at time
2u+m and the smaller-band first moment at u. Both will be supplied by
the previously verified record-scale theorem. -/
theorem middle_interval_loss (N u m i j : ℕ) (μ : Measure ℝᵒᵈ) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ w ∂μ,0 ≤ OrderDual.ofDual w ∧ OrderDual.ofDual w ≤ 1)
    (b d K A p ε : ℝ) (hK : 1 ≤ K) (hA : 0 < A) (he : 0 ≤ ε)
    (hi : u ≤ i) (ht : u+m+u ≤ N) (hpad1 : i+timeWidth u μ b d K+(u+m+u) ≤ N)
    (hpad2 : j+timeWidth u μ b d K+(u+m+u) ≤ N)
    (hfree : freeMean u μ b d ≤ 0)
    (hε : 2*(K+1)*timeScale u μ b d ≤ ε*(A/8))
    (hp : ∀ y : Fin (u+m+u+1),
      p ≤ (Measure.infinitePi (fun _ : Site (u+m+u) => μ)).real {ω | endpointScore y ω b d < -A/4}) :
    let W := timeWidth u μ b d K
    p-ε ≤ (Measure.infinitePi (fun _ : Site N => μ)).real
      {ω | ∀ a : Segment N, Seg.startTime a = u ∧ Seg.len a=m ∧
       i ≤ Seg.startPos a ∧ Seg.startPos a < i+W ∧
       j ≤ Seg.endPos a ∧ Seg.endPos a < j+W → Seg.score a ω b d < -A/8} := by
  classical
  dsimp only
  let P := Measure.infinitePi (fun _ : Site N => μ)
  let W := timeWidth u μ b d K
  let J := MidPair N i j W m
  obtain ⟨l,r,hlr,hru,hband,hW⟩ := timeBand_eq_interval u μ hμ b d K hK
  have hW' : W=r-l+1 := hW
  let s := i-l
  let e := j+r
  have hs : s ≤ i := Nat.sub_le .. 
  have hL (z : J) : s ≤ z.val.1.val ∧ z.val.1.val-s∈timeBand u μ b d K := by
    have hz := z.property
    change i ≤ z.val.1.val ∧ z.val.1.val < i+W ∧ _ at hz
    rw [hband,Finset.mem_Icc]
    unfold s at *
    omega
  have hR (z : J) : z.val.2.val ≤ e ∧ e-z.val.2.val∈timeBand u μ b d K := by
    have hz := z.property
    change i ≤ z.val.1.val ∧ z.val.1.val < i+W ∧ j ≤ z.val.2.val ∧ z.val.2.val < j+W ∧ _ at hz
    rw [hband,Finset.mem_Icc]
    unfold e
    omega
  let mkM (z : J) : Segment N := Seg.make N u z.val.1.val m (z.val.2.val-z.val.1.val)
    (by omega) (by have H := z.property; change i ≤ z.val.1.val ∧ z.val.1.val < i+W ∧ _ at H;omega)
    (by have H := z.property.2.2.2.2.2;omega)
  have hMend (z : J) : Seg.endPos (mkM z)=z.val.2.val := by
    change z.val.1.val+(z.val.2.val-z.val.1.val)=z.val.2.val
    have H := z.property.2.2.2.2.1
    omega
  have hEquiv (ω : Site N → ℝᵒᵈ) :
    (∀ z : J,Seg.score (mkM z) ω b d < -A/8) ↔
    (∀ a : Segment N, Seg.startTime a=u ∧ Seg.len a=m ∧ i ≤ Seg.startPos a ∧
      Seg.startPos a < i+W ∧ j ≤ Seg.endPos a ∧ Seg.endPos a < j+W →
      Seg.score a ω b d < -A/8) := by
    constructor
    · intro H a ha
      let z : J := ⟨(⟨Seg.startPos a,by have := Seg.spaceBound a;omega⟩,
        ⟨Seg.endPos a,by have := Seg.spaceBound a;have := Seg.dispBound a;unfold Seg.endPos;omega⟩),
        ha.2.2.1,ha.2.2.2.1,ha.2.2.2.2.1,ha.2.2.2.2.2,
        by change Seg.startPos a ≤ Seg.endPos a;unfold Seg.endPos;omega,by change Seg.endPos a ≤ Seg.startPos a+m;unfold Seg.endPos;have := Seg.dispBound a;omega⟩
      have heq : mkM z=a := Seg.ext_coords ha.1.symm rfl ha.2.1.symm
        (by change Seg.endPos a-Seg.startPos a=Seg.disp a;unfold Seg.endPos;omega)
      simpa only [heq] using H z
    · intro H z
      apply H
      exact ⟨rfl,rfl,z.property.1,z.property.2.1,
        by rw [hMend]; exact z.property.2.2.1,
        by rw [hMend]; exact z.property.2.2.2.1⟩
  have hset : {ω | ∀ z : J,Seg.score (mkM z) ω b d < -A/8}=
    {ω | ∀ a : Segment N, Seg.startTime a=u ∧ Seg.len a=m ∧ i ≤ Seg.startPos a ∧
      Seg.startPos a < i+W ∧ j ≤ Seg.endPos a ∧ Seg.endPos a < j+W → Seg.score a ω b d < -A/8} := by
    ext ω
    exact hEquiv ω
  change p-ε ≤ P.real _
  rw [←hset]
  by_cases hne : Nonempty J
  · let z₀ : J := Classical.choice hne
    have hle : s ≤ e := by
      have H1 := (hL z₀).1
      have H2 := (hR z₀).1
      have H3 := z₀.property.2.2.2.2.1
      omega
    have hle' : e-s ≤ u+m+u := by
      have H1 := ((mem_timeBand_iff u μ b d K _).mp (hL z₀).2).1
      have H2 := ((mem_timeBand_iff u μ b d K _).mp (hR z₀).2).1
      have H3 := z₀.property.2.2.2.2.2
      have H4 := z₀.property.2.2.2.2.1
      have H5 := (hL z₀).1
      have H6 := (hR z₀).1
      omega
    let f : Segment N := Seg.make N 0 s (u+m+u) (e-s) (by omega) (by omega) hle'
    let mkL (z : J) : Segment N := Seg.make N 0 s u (z.val.1.val-s)
      (by omega) (by omega) (((mem_timeBand_iff u μ b d K _).mp (hL z).2).1)
    let mkR (z : J) : Segment N := Seg.make N (u+m) z.val.2.val u (e-z.val.2.val)
      (by omega) (by have H := z.property;change i ≤ z.val.1.val ∧ z.val.1.val < i+W ∧ j ≤ z.val.2.val ∧ z.val.2.val < j+W ∧ _ at H;omega)
      (((mem_timeBand_iff u μ b d K _).mp (hR z).2).1)
    let q := Fintype.equivFin J
    have hpf : p ≤ P.real {ω | Seg.score f ω b d < -A/4} := by
      let U : Set (Site (u+m+u) → ℝᵒᵈ) := {ω | endpointScore ⟨e-s,by omega⟩ ω b d < -A/4}
      have hmU : MeasurableSet U := measurableSet_lt (endpoint_score_measurable _ b d) measurable_const
      have heq : {ω | Seg.score f ω b d < -A/4} = Seg.env f ⁻¹' U := rfl
      rw [heq,(Seg.env_law f μ).measureReal_preimage hmU.nullMeasurableSet]
      exact hp _
    have HH := middle_actual_loss μ hμ b d K A p ε u m f
      (fun k => mkL (q.symm k)) (fun k => mkM (q.symm k)) (fun k => mkR (q.symm k))
      hA he hfree hε rfl
      (fun k => ⟨rfl,rfl,rfl,(hL (q.symm k)).2⟩)
      (fun k => ⟨by change u=0+u;omega,by
        change (q.symm k).val.1.val=s+((q.symm k).val.1.val-s)
        have H := (hL (q.symm k)).1
        omega,rfl⟩)
      (fun k => ⟨rfl,(hMend (q.symm k)).symm,rfl,(hR (q.symm k)).2,by
        change (q.symm k).val.2.val+(e-(q.symm k).val.2.val)=s+(e-s)
        have H := (hR (q.symm k)).1
        omega⟩) hpf
    have hEq : {ω | ∀ k,Seg.score (mkM (q.symm k)) ω b d < -A/8}=
      {ω | ∀ z : J,Seg.score (mkM z) ω b d < -A/8} := by
      ext ω
      constructor
      · intro H z
        simpa only [Equiv.symm_apply_apply] using H (q z)
      · intro H k
        exact H (q.symm k)
    rwa [hEq] at HH
  · have hEq : {ω | ∀ z : J,Seg.score (mkM z) ω b d < -A/8}=univ := by
      ext ω
      simp only [mem_setOf_eq,mem_univ,iff_true]
      exact fun z => False.elim (hne ⟨z⟩)
    rw [hEq,probReal_univ]
    have H := (hp (0 : Fin (u+m+u+1))).trans measureReal_le_one
    linarith only [H,he]

#print axioms middle_interval_loss
end KpzJumpAudit.FiniteLPP
