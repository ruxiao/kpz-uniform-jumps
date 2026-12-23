import JumpSwitchChoice
import JumpCoherentRead
import JumpConditionalGap

noncomputable section
open Classical MeasureTheory Set ProbabilityTheory LPP LPP.LowerTail
namespace KpzJumpAudit

theorem padded_eq_prefix {N M : ℕ} (G : ReadGrid N M) (u : ℤ)
    (z z' : Fin N→ℝ) (h : ∀ i : Fin N,i.val<M→z i=z' i) :
    paddedEnvironment G u z=paddedEnvironment G u z' := by
  funext v
  unfold paddedEnvironment readWeights
  split
  · exact h _ (Classical.choose ‹∃ i : Fin M, _›).isLt
  · rfl

theorem partial_prefix_unique {A : Type*} [MeasurableSpace A] {N M : ℕ}
    (D : PartialSelector N M A) (raw x y : Fin N→A)
    (hx : ∀ i : Fin M,x ⟨i.val,lt_of_lt_of_le i.isLt D.bound⟩=raw (D.desired i x))
    (hy : ∀ i : Fin M,y ⟨i.val,lt_of_lt_of_le i.isLt D.bound⟩=raw (D.desired i y)) :
    ∀ i : Fin N,i.val<M→x i=y i := by
  have hh (n : ℕ) : ∀ i : Fin N, i.val=n→i.val<M→x i=y i := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro i hi hm
      let k : Fin M := ⟨i.val,hm⟩
      have hk : (⟨k.val,lt_of_lt_of_le k.isLt D.bound⟩:Fin N)=i := Fin.ext rfl
      have he := D.depends_prefix k x y (fun j hj=>by
        change j.val < i.val at hj
        exact ih j.val (by omega) j rfl (by omega))
      rw [←hk,hx,hy,he]
  exact fun i hi=>hh i.val i rfl hi

def squareGapIndex (T : ℕ) (hT : 0<T) (u : ℤ) (v : Site) : Fin ((T+1)*T) :=
  if h : ∃ k : Fin (T*T), (squareReadGrid T).site k=((layer v+u).toNat,v.1) then
    (squareReadGrid T).leftIndex (Classical.choose h)
  else ⟨0,by positivity⟩

theorem squareGapIndex_raw (T : ℕ) (hT : 0<T) (r u : ℤ) (hr : 0≤r) (hu : 0≤u)
    (v : Site) (hv : (0:Site)≤v ∨ rightSource r u≤v) (ht : layer v+u<T) :
    (squareReadGrid T).raw (squareGapIndex T hT u v)=(layer v+u,v.1) := by
  let G := squareReadGrid T
  have he := reachable_cone_in_square r u hr hu T v hv ht
  unfold squareGapIndex
  rw [dite_eq_left he,G.leftAddr]
  have h := Classical.choose_spec he
  rw [h]
  simp [Int.toNat_of_nonneg (reachable_time_nonneg r u hr hu hv)]

/-- This is the concrete iid switch-site reveal in the true two-source
competition. The same original field drives the earlier canonical output. -/
theorem actual_fresh_switch (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (p : ℝ) (r u : ℤ) (hr : 0<r) (hu : 0<u) (z : Site)
    (hAz : (0:Site)≤z) (hCz : rightSource r u≤z)
    (T : ℕ) (hT : 0<T) (hTz : (T:ℤ)=layer z+u) :
    let G := squareReadGrid T
    let Z := actualOutput G p r u hr.le hu.le
    let W := finiteCompetitionField p r u hr.le hu.le T
    ∃ U : (Site→ℝ)→ℝ,
      MeasurePreserving U (iid μ) μ ∧
      IndepFun (fun ω (i : {i : Fin ((T+1)*T) // i.val<T*T})=>Z ω i.val) U (iid μ) ∧
      ∀ ω, actualLeft (W ω) p r u z →
        ∃ (π : LPP.Path (rightSource r u) z) (n : ℕ),
          goodSwitch p r u π n (W ω) ∧ U ω=ω (pathVertex π n) := by
  let G := squareReadGrid T
  let P := Measure.pi fun _ : Fin ((T+1)*T)=>μ
  let Z := actualOutput G p r u hr.le hu.le
  let W := finiteCompetitionField p r u hr.le hu.le T
  let A := paddedEnvironment G u
  let D := actualCompetitionSelector G p r u hr.le hu.le
  have hA : Measurable A := Measurable.of_eval fun _=>readWeights_measurable G _ _
  obtain ⟨J,sel,π,n,hsel,hswitch⟩ := actual_switch_select p r u hr hu z hCz
  let E := {x | actualLeft (A x) p r u z}
  have hE : MeasurableSet E := hA (actualLeft_measurable p r u z)
  let v (i : Fin J) := pathVertex (π i) (n i)
  let gap (x : Fin ((T+1)*T)→ℝ) := squareGapIndex T hT u (v (sel (A x)))
  have hg : Measurable gap := (measurable_of_finite (fun i : Fin J=>squareGapIndex T hT u (v i))).comp (hsel.comp hA)
  have unused : ∀ x∈E,∀ k : Fin (T*T),gap x≠D.desired k x := by
    intro x hx k he
    have hs := hswitch (A x) hx
    let a := v (sel (A x))
    let b := pathVertex (π (sel (A x))) (n (sel (A x))+1)
    have ha : rightSource r u≤a := pathVertex_reachable _ _ hs.1.le
    have hl : layer a<layer z := by
      have H := pathVertex_layer (π (sel (A x))) (n (sel (A x))) hs.1.le
      have L := (π (sel (A x))).length_eq
      change layer a=layer (rightSource r u)+(n (sel (A x)):ℤ) at H
      change ((π (sel (A x))).length:ℤ)=layer z-layer (rightSource r u) at L
      have hk : n (sel (A x))<(π (sel (A x))).length := hs.1
      omega
    have hraw : G.raw (gap x)=(layer a+u,a.1) :=
      squareGapIndex_raw T hT r u hr.le hu.le a (Or.inr ha) (by omega)
    have hvert : b=north a := actual_switch_is_vertical (A x) p r u
      (pathVertex_step _ _ hs.1) hs.2.2.1 hs.2.2.2
    have ht : layer b=layer a+1 := Step.layer_eq (Or.inr hvert)
    have hfst : b.1=a.1 := by rw [hvert];rfl
    have hR : paddedFrontier G p r u x (layer a+u)≤a.1 := by
      unfold paddedFrontier
      rw [add_sub_cancel_right]
      exact le_of_not_gt hs.2.2.1
    have hL : a.1<paddedFrontier G p r u x (layer a+u+1) := by
      unfold paddedFrontier
      rw [show layer a+u+1-u=layer b by omega,←hfst]
      exact hs.2.2.2
    have H := congrArg G.raw he
    change G.raw (gap x)=G.raw (actualGridChoice G p r u k x) at H
    rw [hraw,actualGridChoice_addr] at H
    exact readShift_gap (paddedFrontier G p r u x) _ _ hR hL _ H.symm
  let g := conditionalGap D (square_read_strict_padding T hT) E hE
    (fun x y h=>by change actualLeft (A x) p r u z ↔ actualLeft (A y) p r u z; have he : A x=A y := padded_eq_prefix G u x y h; rw [he])
    gap hg (fun x y h=>by unfold gap; have he : A x=A y := padded_eq_prefix G u x y h; rw [he]) unused
  obtain ⟨F,hF,hread,hfGap,hInd,hLaw⟩ := reveal_with_fresh_gap μ D g
  let U0 (x : Fin ((T+1)*T)→ℝ) := x (g.gap (F x))
  let R := rawProjection G u
  have hPref (ω : Site→ℝ) : ∀ i : Fin ((T+1)*T),i.val<T*T→F (R ω) i=Z ω i :=
    partial_prefix_unique D (R ω) (F (R ω)) (Z ω) (hread _)
      (partial_reveal_spec D (R ω))
  have hEnv (ω : Site→ℝ) : A (F (R ω))=W ω :=
    padded_eq_prefix G u _ _ (hPref ω)
  let X (x : Fin ((T+1)*T)→ℝ) (i : {i : Fin ((T+1)*T) // i.val<T*T}) := F x i.val
  have hmX : Measurable X := Measurable.of_eval fun i=>(measurable_pi_apply i.val).comp hF.measurable
  have hRaw := rawProjection_preserving μ G u
  have hInd' : IndepFun (X ∘ R) (U0 ∘ R) (iid μ) := by
    rw [indepFun_iff_measure_inter_preimage_eq_mul] at hInd ⊢
    intro s t hs ht
    change (iid μ) (R ⁻¹' (X ⁻¹' s ∩ U0 ⁻¹' t)) =
      (iid μ) (R ⁻¹' (X ⁻¹' s))*(iid μ) (R ⁻¹' (U0 ⁻¹' t))
    rw [hRaw.measure_preimage ((hmX hs).inter (hLaw.measurable ht)).nullMeasurableSet,
      hRaw.measure_preimage (hmX hs).nullMeasurableSet,
      hRaw.measure_preimage (hLaw.measurable ht).nullMeasurableSet]
    exact hInd s t hs ht
  have hcomp : (fun ω (i : {i : Fin ((T+1)*T) // i.val<T*T})=>F (R ω) i.val) =
      (fun ω (i : {i : Fin ((T+1)*T) // i.val<T*T})=>Z ω i.val) :=
    funext fun ω=>funext fun i=>hPref ω i.val i.property
  change IndepFun (fun ω (i : {i : Fin ((T+1)*T) // i.val<T*T})=>F (R ω) i.val) (U0 ∘ R) (iid μ) at hInd'
  rw [hcomp] at hInd'
  refine ⟨U0 ∘ R,hLaw.comp (rawProjection_preserving μ G u),hInd',?_⟩
  intro ω hω
  have hE' : F (R ω)∈E := by change actualLeft (A (F (R ω))) p r u z; rw [hEnv]; exact hω
  have hj := hswitch (W ω) hω
  refine ⟨π (sel (W ω)),n (sel (W ω)),hj,?_⟩
  change R ω (g.gap (F (R ω)))=ω (v (sel (W ω)))
  have H : g.gap (F (R ω))=gap (F (R ω)) := conditionalGap_on D _ E hE _ gap hg _ unused _ hE'
  rw [H]
  let a := v (sel (W ω))
  have hraw : G.raw (squareGapIndex T hT u a)=(layer a+u,a.1) := by
    apply squareGapIndex_raw _ _ r u hr.le hu.le a (Or.inr (pathVertex_reachable _ _ hj.1.le))
    have hv := pathVertex_layer (π (sel (W ω))) (n (sel (W ω))) hj.1.le
    have ln := (π (sel (W ω))).length_eq
    change layer a=layer (rightSource r u)+(n (sel (W ω)):ℤ) at hv
    change ((π (sel (W ω))).length:ℤ)=layer z-layer (rightSource r u) at ln
    have hk : n (sel (W ω))<(π (sel (W ω))).length := hj.1
    omega
  have he : gap (F (R ω))=squareGapIndex T hT u a := by unfold gap; rw [hEnv]
  change ω (rawSite G u (gap (F (R ω))))=ω a
  rw [he,rawSite,hraw]
  simp [site_layer]

#print axioms actual_fresh_switch
end KpzJumpAudit
