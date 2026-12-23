import JumpUniformInterceptDerivative

set_option maxHeartbeats 1200000
noncomputable section
open Classical MeasureTheory Set Topology LPP.Shape LPP.Landscape
namespace KpzJumpAudit.FiniteLPP

/-- Compact-uniform shrinking of the actual shape sublevel. The
unique contact and continuous supporting intercept suffice,
independently of any power comparison or curvature hypothesis. -/
theorem uniform_deficit_width_shrink (a e ε : ℝ) (hae : a≤e) (hε : 0<ε) :
    ∃ τ : ℝ,0<τ ∧ ∀ d∈Icc a e,∀ s : ℝ,0≤s→s<τ →
      deficitWidth LPP.uniformWeights d s≤2*ε := by
  let μ := LPP.uniformWeights
  let hμ := LPP.uniform_conditionB
  let D := Icc a e ×ˢ Icc (0:ℝ) 1
  let G : ℝ×ℝ→ℝ := fun p=>shapeDeficit μ p.1 p.2
  let F : ℝ×ℝ→ℝ := fun p=>abs (p.2-uniformContact p.1)
  let E := D ∩ F ⁻¹' Ici ε
  have hD : IsCompact D := isCompact_Icc.prod isCompact_Icc
  have hFc : Continuous F := (continuous_snd.sub (uniformContact_continuous.comp continuous_fst)).abs
  have hE : IsCompact E := hD.inter_right (isClosed_Ici.preimage hFc)
  have hb : Continuous (intercept (simplex μ)) := continuous_iff_continuousAt.mpr
    (fun d=>(uniform_intercept_hasDerivAt d).continuousAt)
  have hG : ContinuousOn G D := by
    unfold G shapeDeficit
    apply ((hb.comp continuous_fst).continuousOn.add (continuous_fst.mul continuous_snd).continuousOn).sub
    apply (continuousOn_simplex hμ).comp continuous_snd.continuousOn
    exact fun p hp=>hp.2
  have hpos (p : ℝ×ℝ) (hp : p∈E) : 0<G p := by
    have H := deficit_nonnegative μ hμ p.1 p.2 hp.1.2
    refine lt_of_le_of_ne H ?_
    intro hz
    obtain ⟨v,hv,huniq⟩ := uniform_contact_unique p.1
    have h₁ := huniq p.2 ⟨hp.1.2,hz.symm⟩
    have h₂ := huniq (uniformContact p.1) (uniformContact_spec p.1)
    have hsep : ε≤abs (p.2-uniformContact p.1) := hp.2
    rw [h₁.trans h₂.symm,sub_self,abs_zero] at hsep
    linarith
  have hgap : ∃ τ : ℝ,0<τ ∧ ∀ p∈E,τ≤G p := by
    by_cases hne : E.Nonempty
    · obtain ⟨p,hp,hmin⟩ := hE.exists_isMinOn hne (hG.mono Set.inter_subset_left)
      exact ⟨G p,hpos p hp,fun q hq=>isMinOn_iff.mp hmin q hq⟩
    · exact ⟨1,zero_lt_one,fun _ hp=>(hne ⟨_,hp⟩).elim⟩
  obtain ⟨τ,hτ,HT⟩ := hgap
  refine ⟨τ,hτ,?_⟩
  intro d hd s hs hsmall
  have H (x : ℝ) (hx : x∈deficitSet μ d s) : |x-uniformContact d|<ε := by
    by_contra! h
    have h' := HT (d,x) ⟨⟨hd,hx.1⟩,h⟩
    change τ≤shapeDeficit μ d x at h'
    linarith only [h',hx.2,hsmall]
  apply deficitWidth_le μ hμ d s _ hs
  intro x hx y hy
  have hx' := abs_lt.mp (H x hx)
  have hy' := abs_lt.mp (H y hy)
  rw [abs_le]
  constructor <;> linarith only [hx'.1,hx'.2,hy'.1,hy'.2]

/-- Actual fixed-law width divided by T vanishes uniformly on a
compact slope interval, with a common strip scale. -/
theorem uniform_width_compact_shrink (a e : ℝ) (hae : a≤e) :
    ∃ r : ℕ,10≤r ∧ ∀ ε : ℝ,0<ε→∃ T₀ : ℕ,∀ d∈Icc a e,∀ T : ℕ,T₀≤T→
        let b := intercept (simplex LPP.uniformWeights) d
        (timeWidth T (LPP.uniformWeights:Measure ℝᵒᵈ) b d ((r:ℝ)^4):ℝ)≤ε*T := by
  let μ := LPP.uniformWeights
  obtain ⟨r,hr,C₁,C₂,C₃,L,U,hC₁,hC₂,hC₃,hL,hU,Hscale,_⟩ := uniform_all_scales_and_loss_compact a e hae
  refine ⟨r,hr,?_⟩
  intro ε hε
  obtain ⟨τ,hτ,Hτ⟩ := uniform_deficit_width_shrink a e (ε/(2*U)) hae (by positivity)
  let T₀ := ⌈2*C₂/τ^2⌉₊+1
  refine ⟨T₀,?_⟩
  intro d hd T hT
  dsimp only
  let b := intercept (simplex μ) d
  let A := timeScale T (μ:Measure ℝᵒᵈ) b d
  let W := timeWidth T (μ:Measure ℝᵒᵈ) b d ((r:ℝ)^4)
  have hTpos : 0<T := by unfold T₀ at hT;omega
  have hTr : 0<(T:ℝ) := by exact_mod_cast hTpos
  have hA : 0<A := zero_lt_one.trans_le (timeScale_ge_one T _ b d)
  have hW : W≤T+1 := by unfold W timeWidth timeBand;exact (Finset.card_filter_le _ _).trans_eq (by simp)
  have hWr : (W:ℝ)≤2*T := by
    have h := (show (W:ℝ)≤T+1 by exact_mod_cast hW)
    have ht : (1:ℝ)≤T := by exact_mod_cast hTpos
    linarith
  have hscale := Hscale d hd T hTpos
  have hreverse : A^2≤C₂*(W:ℝ) := hscale.2.1
  have hTτ : 2*C₂<τ^2*T := by
    have h : 2*C₂/τ^2<(T:ℝ) := (Nat.le_ceil (2*C₂/τ^2)).trans_lt (by exact_mod_cast (show ⌈2*C₂/τ^2⌉₊<T by unfold T₀ at hT;omega))
    have h' := (div_lt_iff₀ (sq_pos_of_pos hτ)).mp h
    nlinarith only [h']
  have hsmall : A/T<τ := by
    apply (div_lt_iff₀ hTr).2
    by_contra! H
    have hsq := pow_le_pow_left₀ (by positivity : 0≤τ*T) H 2
    have hmul := mul_le_mul_of_nonneg_left hWr hC₂.le
    have hmul' := mul_lt_mul_of_pos_right hTτ hTr
    nlinarith only [hsq,hreverse,hmul,hmul']
  have hwidth := Hτ d hd (A/T) (by positivity) hsmall
  have hUwidth : (W:ℝ)≤U*T*deficitWidth μ d (A/T) := hscale.2.2.2.2
  calc
    (W:ℝ)≤U*T*deficitWidth μ d (A/T) := hUwidth
    _≤U*T*(2*(ε/(2*U))) := mul_le_mul_of_nonneg_left hwidth (by positivity)
    _=ε*T := by field_simp

#print axioms uniform_width_compact_shrink
#print axioms uniform_deficit_width_shrink
end KpzJumpAudit.FiniteLPP
