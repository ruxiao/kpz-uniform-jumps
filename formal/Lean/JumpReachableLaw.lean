import JumpCoherentRead

noncomputable section
open Classical MeasureTheory Set Filter LPP LPP.LowerTail
namespace KpzJumpAudit

abbrev Reach (r u : ℤ) := {v : Site // (0:Site)≤v ∨ rightSource r u≤v}

def reachOutput (p : ℝ) (r u : ℤ) (hr : 0≤r) (hu : 0≤u)
    (ω : Site→ℝ) (v : Reach r u) : ℝ :=
  finiteCompetitionField p r u hr hu ((layer v.val+u).toNat+1) ω v.val

theorem reachOutput_measurable (p : ℝ) (r u : ℤ) (hr : 0≤r) (hu : 0≤u) :
    Measurable (reachOutput p r u hr hu) := by
  apply Measurable.of_eval
  intro v
  let N := (layer v.val+u).toNat+1
  let G := squareReadGrid N
  have hO := (actualOutput_preserving (Measure.dirac (0:ℝ)) G p r u hr hu).measurable
  exact (readWeights_measurable G _ _).comp hO

theorem reachOutput_finite (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (p : ℝ) (r u : ℤ) (hr : 0≤r) (hu : 0≤u) (S : Finset (Reach r u)) :
    MeasurePreserving (fun ω (k : S)=>reachOutput p r u hr hu ω k.val)
      (iid μ) (Measure.pi (fun _ : S=>μ)) := by
  let T := ∑ v∈S,((layer v.val+u).toNat+1)
  let G := squareReadGrid T
  have hlt (v : S) : layer v.val.val+u<T := by
    have H := Finset.single_le_sum
      (f:=fun v : Reach r u=>((layer v.val+u).toNat+1)) (fun i _=>Nat.zero_le _) v.property
    have hh := reachable_time_nonneg r u hr hu v.val.property
    change (layer v.val.val+u).toNat+1≤T at H
    omega
  let k (v : S) : Fin (T*T) := Classical.choose (reachable_cone_in_square r u hr hu T v.val.val v.val.property (hlt v))
  have hk (v : S) : G.site (k v)=((layer v.val.val+u).toNat,v.val.val.1) :=
    Classical.choose_spec (reachable_cone_in_square r u hr hu T v.val.val v.val.property (hlt v))
  let j (v : S) : Fin ((T+1)*T) := ⟨(k v).val,lt_of_lt_of_le (k v).isLt G.bound⟩
  have hj : Function.Injective j := by
    intro a b H
    have hK : k a=k b := Fin.ext (congrArg (fun t : Fin ((T+1)*T)=>t.val) H)
    have he := (hk a).symm.trans ((congrArg G.site hK).trans (hk b))
    have ht := congrArg Prod.fst he
    have hx := congrArg Prod.snd he
    change a.val.val.1=b.val.val.1 at hx
    have h1 := reachable_time_nonneg r u hr hu a.val.property
    have h2 := reachable_time_nonneg r u hr hu b.val.property
    have hL : layer a.val.val=layer b.val.val := by
      change (layer a.val.val+u).toNat=(layer b.val.val+u).toNat at ht
      omega
    apply Subtype.ext
    apply Subtype.ext
    have H1 := site_layer a.val.val
    have H2 := site_layer b.val.val
    rw [←H1,←H2,hL,hx]
  have hProj : MeasurePreserving (fun z : Fin ((T+1)*T)→ℝ=>fun v : S=>z (j v))
      (Measure.pi fun _ : Fin ((T+1)*T)=>μ) (Measure.pi fun _ : S=>μ) := by
    rw [←Measure.infinitePi_eq_pi,←Measure.infinitePi_eq_pi]
    exact ⟨Measurable.of_eval fun _=>measurable_pi_apply _,
      Measure.map_infinitePi_infinitePi_of_inj (P:=fun _ : Fin ((T+1)*T)=>μ) hj⟩
  apply (hProj.comp (actualOutput_preserving μ G p r u hr hu)).congr
    (Measurable.of_eval fun v=>(measurable_pi_apply v.val).comp (reachOutput_measurable p r u hr hu))
  apply Eventually.of_forall
  intro ω
  funext v
  let a : Site := v.val.val
  have hco := finiteCompetitionField_coherent p r u hr hu T ((layer a+u).toNat+1) ω a v.val.property
    (hlt v) (by omega)
  let out := actualOutput G p r u hr hu ω
  change out (j v)=finiteCompetitionField p r u hr hu ((layer a+u).toNat+1) ω a
  rw [←hco]
  change out (j v)=readWeights G out (layer a+u).toNat a.1
  rw [←readWeights_at_site G out (k v),hk v]

theorem reachable_iid_law (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (p : ℝ) (r u : ℤ) (hr : 0≤r) (hu : 0≤u) :
    MeasurePreserving (reachOutput p r u hr hu) (iid μ) (Measure.infinitePi fun _ : Reach r u=>μ) := by
  refine ⟨reachOutput_measurable p r u hr hu,?_⟩
  apply ((Measure.isProjectiveLimit_infinitePi (fun _ : Reach r u=>μ)).unique ?_).symm
  intro S
  rw [Measure.map_map (Finset.measurable_restrict S) (reachOutput_measurable p r u hr hu)]
  exact (reachOutput_finite μ p r u hr hu S).map_eq

#print axioms reachable_iid_law
end KpzJumpAudit
