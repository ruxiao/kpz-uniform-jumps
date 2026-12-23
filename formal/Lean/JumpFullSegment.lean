import JumpSegmentBoth
import JumpSlabProbability

noncomputable section
open MeasureTheory Set
namespace KpzJumpAudit.FiniteLPP

/-- A translated full-height path event, with arbitrary source in an
interval, is exactly embedded into a finite common slab. -/
theorem fullSegment_to_slab (N n l m : ℕ) (hN : l+n+m≤N)
    (a : Segment N) (ht : Seg.startTime a=0) (hh : Seg.len a=n)
    (hl : l≤Seg.startPos a) (hr : Seg.startPos a≤l+m)
    (ω : Site N → ℝᵒᵈ) (b d : ℝ) :
    let s : Fin (m+1) := ⟨Seg.startPos a-l,by omega⟩
    let e : Fin (n+m+1) := ⟨Seg.startPos a-l+Seg.disp a,by have := Seg.dispBound a;omega⟩
    let X (v : Site (n+m)) := ω (translateSite N 0 l (n+m) (by omega) (by omega) v)
    Seg.score a ω b d=slabEndpoint n m s e X b d := by
  dsimp only
  let s : Fin (m+1) := ⟨Seg.startPos a-l,by omega⟩
  let e : Fin (n+m+1) := ⟨Seg.startPos a-l+Seg.disp a,by have := Seg.dispBound a;omega⟩
  let X (v : Site (n+m)) := ω (translateSite N 0 l (n+m) (by omega) (by omega) v)
  have he : e.val≤s.val+n := by dsimp [e,s];have := Seg.dispBound a;omega
  change Seg.score a ω b d=slabEndpoint n m s e X b d
  rw [slabEndpoint_eq n m s e he]
  obtain ⟨v,hv⟩ := a
  rcases v with ⟨t,x,h,y⟩
  change t.val=0 at ht
  change h.val=n at hh
  subst n
  have ht' : t=0 := Fin.ext ht
  subst t
  change l≤x.val at hl
  change x.val≤l+m at hr
  have henv : Seg.env (⟨(0,x,h,y),hv⟩ : Segment N) ω = slabEnv h.val m s X := by
    funext v
    change ω (translateSite N 0 x.val h.val _ _ v) =
      ω (translateSite N 0 l (h.val+m) _ _ (translateSite (h.val+m) 0 s.val h.val _ _ v))
    congr 1
    apply Prod.ext <;> apply Fin.ext <;> simp [translateSite,s,Seg.startPos] <;> omega
  have hfin : (⟨e.val-s.val,by omega⟩ : Fin (h.val+1)) =
      ⟨y.val,Nat.lt_succ_of_le hv.2.2⟩ := by
    apply Fin.ext
    dsimp [e,s,Seg.startPos,Seg.disp]
    omega
  unfold Seg.score
  rw [henv,hfin]
  rfl

theorem fullSegment_freeHigh_bound (N n l m k : ℕ) (hN : l+n+m≤N)
    (μ : Measure ℝᵒᵈ) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ w ∂μ,0≤OrderDual.ofDual w ∧ OrderDual.ofDual w≤1)
    (b d K z H : ℝ) (hK : 3≤K) (hz : 4*(K+1)≤z)
    (hfree : ∀ h,freeMean h μ b d≤0) (hm : m+1≤k*timeWidth n μ b d K)
    (hH : z*timeScale n μ b d<H)
    (P : Segment N → Prop)
    (hP : ∀ a,P a → Seg.startTime a=0 ∧ Seg.len a=n ∧ l≤Seg.startPos a ∧ Seg.startPos a≤l+m) :
    (Measure.infinitePi (fun _ : Site N => μ)).real (segEvent N P b d H)≤k*(8/z) := by
  let X (ω : Site N → ℝᵒᵈ) (v : Site (n+m)) :=
    ω (translateSite N 0 l (n+m) (by omega) (by omega) v)
  let G := slabFreeHigh n m b d (z*timeScale n μ b d)
  have hX : MeasurePreserving X (Measure.infinitePi (fun _ : Site N => μ))
      (Measure.infinitePi (fun _ : Site (n+m) => μ)) :=
    translated_law μ N 0 l (n+m) (by omega) (by omega)
  have hsub : segEvent N P b d H⊆X ⁻¹' G := by
    rintro ω ⟨a,ha,hs⟩
    obtain ⟨ht,hh,hl,hr⟩ := hP a ha
    let s : Fin (m+1) := ⟨Seg.startPos a-l,by omega⟩
    let e : Fin (n+m+1) := ⟨Seg.startPos a-l+Seg.disp a,by have := Seg.dispBound a;omega⟩
    have he := fullSegment_to_slab N n l m hN a ht hh hl hr ω b d
    change Seg.score a ω b d=slabEndpoint n m s e (X ω) b d at he
    have hb : slabEndpoint n m s e (X ω) b d≤freeScore n (slabEnv n m s (X ω)) b d := freeScore_ge_endpoint _ _ b d
    exact ⟨s,by linarith only [hs,he,hb,hH]⟩
  have hp := measureReal_mono (μ := Measure.infinitePi (fun _ : Site N => μ)) hsub
  rw [hX.measureReal_preimage (slabFreeHigh_measurable n m b d _).nullMeasurableSet] at hp
  exact hp.trans (slabFreeHigh_cover_probability n m k μ hμ b d K z hK hz hfree hm)

theorem fullSegment_right_bound (N n l m : ℕ) (hN : l+n+m≤N)
    (μ : Measure ℝᵒᵈ) [IsProbabilityMeasure μ] (f : Fin (n+1)) (b d u : ℝ)
    (P : Segment N → Prop)
    (hP : ∀ a,P a → Seg.startTime a=0 ∧ Seg.len a=n ∧ l≤Seg.startPos a ∧ Seg.startPos a≤l+m ∧
      m+f.val≤Seg.disp a) :
    (Measure.infinitePi (fun _ : Site N => μ)).real (segEvent N P b d (-u)) ≤
      (Measure.infinitePi (fun _ : Site (n+m) => μ)).real (slabRightUnion n m f b d u) := by
  let X (ω : Site N → ℝᵒᵈ) (v : Site (n+m)) :=
    ω (translateSite N 0 l (n+m) (by omega) (by omega) v)
  have hX : MeasurePreserving X (Measure.infinitePi (fun _ : Site N => μ))
      (Measure.infinitePi (fun _ : Site (n+m) => μ)) :=
    translated_law μ N 0 l (n+m) (by omega) (by omega)
  have hsub : segEvent N P b d (-u)⊆X ⁻¹' slabRightUnion n m f b d u := by
    rintro ω ⟨a,ha,hs⟩
    obtain ⟨ht,hh,hl,hr,hf⟩ := hP a ha
    let s : Fin (m+1) := ⟨Seg.startPos a-l,by omega⟩
    let e : Fin (n+m+1) := ⟨Seg.startPos a-l+Seg.disp a,by have := Seg.dispBound a;omega⟩
    have he := fullSegment_to_slab N n l m hN a ht hh hl hr ω b d
    change Seg.score a ω b d=slabEndpoint n m s e (X ω) b d at he
    refine ⟨s,e,?_,?_,he ▸ hs⟩
    · dsimp [e];omega
    · dsimp [s,e];have := Seg.dispBound a;omega
  have hp := measureReal_mono (μ := Measure.infinitePi (fun _ : Site N => μ)) hsub
  rwa [hX.measureReal_preimage (slabRightUnion_measurable n m f b d u).nullMeasurableSet] at hp

theorem fullSegment_left_bound (N n l m : ℕ) (hN : l+n+m≤N)
    (μ : Measure ℝᵒᵈ) [IsProbabilityMeasure μ] (f : Fin (n+1)) (b d u : ℝ)
    (P : Segment N → Prop)
    (hP : ∀ a,P a → Seg.startTime a=0 ∧ Seg.len a=n ∧ l≤Seg.startPos a ∧ Seg.startPos a≤l+m ∧
      Seg.disp a+m≤f.val) :
    (Measure.infinitePi (fun _ : Site N => μ)).real (segEvent N P b d (-u)) ≤
      (Measure.infinitePi (fun _ : Site (n+m) => μ)).real (slabLeftUnion n m f b d u) := by
  let X (ω : Site N → ℝᵒᵈ) (v : Site (n+m)) :=
    ω (translateSite N 0 l (n+m) (by omega) (by omega) v)
  have hX : MeasurePreserving X (Measure.infinitePi (fun _ : Site N => μ))
      (Measure.infinitePi (fun _ : Site (n+m) => μ)) :=
    translated_law μ N 0 l (n+m) (by omega) (by omega)
  have hsub : segEvent N P b d (-u)⊆X ⁻¹' slabLeftUnion n m f b d u := by
    rintro ω ⟨a,ha,hs⟩
    obtain ⟨ht,hh,hl,hr,hf⟩ := hP a ha
    let s : Fin (m+1) := ⟨Seg.startPos a-l,by omega⟩
    let e : Fin (n+m+1) := ⟨Seg.startPos a-l+Seg.disp a,by have := Seg.dispBound a;omega⟩
    have he := fullSegment_to_slab N n l m hN a ht hh hl hr ω b d
    change Seg.score a ω b d=slabEndpoint n m s e (X ω) b d at he
    refine ⟨s,e,?_,?_,?_,he ▸ hs⟩
    · dsimp [e,s];omega
    · dsimp [s,e];have := Seg.dispBound a;omega
    · dsimp [e];omega
  have hp := measureReal_mono (μ := Measure.infinitePi (fun _ : Site N => μ)) hsub
  rwa [hX.measureReal_preimage (slabLeftUnion_measurable n m f b d u).nullMeasurableSet] at hp

#print axioms fullSegment_to_slab
#print axioms fullSegment_freeHigh_bound
#print axioms fullSegment_right_bound
#print axioms fullSegment_left_bound
end KpzJumpAudit.FiniteLPP
