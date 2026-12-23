import JumpEdgeUpper
import JumpRayRate
import JumpL1Envelope

noncomputable section
open MeasureTheory Set Filter Topology Real LPP LPP.Shape LPP.Stationary LPP.Directional LPP.Landscape
open scoped ENNReal
namespace KpzJumpAudit

/-- L1 convergence of the finite edge difference on the outer
recovering law, when its ray provides the appropriate upper bracket.
The rare-bracket failure bound is derived from actual ray concentration,
not assumed as uniform integrability. -/
theorem edge_L1_with_outer {ν : ProbabilityMeasure State} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : ConditionB μ) (hν : RecoveringLaw (iidLaw μ) ν)
    (v c p C δ : ℝ) (hv : v∈Ioo (0:ℝ) 1) (hC : 0<C) (hδ : 0<δ)
    (horizontal : Bool) (x : Site) (z : ℕ→Site) (hz : InDirection v z)
    (hside : if horizontal then c<v else v<c)
    (hgap : ∀ u∈wrongSet horizontal c,δ≤planeDeficit μ p u)
    (hm : ∀ (x u : Site),u=(1,0)∨u=(0,1)∨u=(1,-1) → ∀ r:ℝ,1≤r→∀ n:ℕ,
      eLpNorm (centeredMax p (price μ p) x u n) (ENNReal.ofReal r) (ν : Measure State)≤
        ENNReal.ofReal (C*r*√(n:ℝ)))
    (hi : ∀ x,Integrable (fromZero x) (ν : Measure State))
    (B : BusemannField) (hB : Measurable B) (hBl : BusemannLimit μ v B)
    (hiB : Integrable (fun ω=>B ω x (edgeEnd horizontal x)) (iid μ))
    (hbracket : ∀ᵐ s ∂(ν : Measure State),∀ᶠ n in atTop,
      edgeDifference (weights s) horizontal x (z n) ≤ increment s x (edgeEnd horizontal x)) :
    Tendsto (fun n=>∫ ω,|edgeDifference ω horizontal x (z n)-B ω x (edgeEnd horizontal x)| ∂iid μ)
      atTop (𝓝 0) := by
  let y := edgeEnd horizontal x
  let P := (ν : Measure State)
  let X (n : ℕ) (s : State) := edgeDifference (weights s) horizontal x (z n)
  let Y (s : State) := B (weights s) x y
  let G (s : State) := increment s x y
  let K (n : ℕ) : ℝ := (relativeLength y (z n):ℝ)+1
  let E (n : ℕ) := rayWrong y (relativeLength y (z n)) (wrongSet horizontal c)
  have hw := hν.weights_preserving rfl
  have hBm : Measurable (fun ω=>B ω x y) :=
    (measurable_pi_apply y).comp ((measurable_pi_apply x).comp hB)
  have hX (n : ℕ) : Measurable (X n) := (edgeDifference_measurable _ _ _).comp hw.measurable
  have hY : Measurable Y := hBm.comp hw.measurable
  have hG : Measurable G := (continuous_increment x y).measurable
  have hiY : Integrable Y P := hw.integrable_comp_of_integrable hiB
  have hiG : Integrable G P := by
    have H := (hi y).sub (hi x)
    refine H.congr (ae_of_all _ fun s => ?_)
    change fromZero y s-fromZero x s=increment s x y
    unfold fromZero increment
    ring
  have hlim : ∀ᵐ s ∂P,Tendsto (fun n=>X n s) atTop (𝓝 (Y s)) := by
    filter_upwards [hw.quasiMeasurePreserving.ae hBl] with s hs
    exact hs x y z hz
  have hweights : ∀ᵐ s ∂P,∀ w,weights s w∈Icc (0:ℝ) 1 := hw.quasiMeasurePreserving.ae hμ.ae_weights
  have hbound : ∀ᶠ n in atTop,∀ᵐ s ∂P,0≤X n s ∧ X n s≤K n := by
    filter_upwards [hz.eventually_le hv y] with n hn
    filter_upwards [hweights] with s hs
    exact edgeDifference_bounds _ hs horizontal x (z n) hn
  have hYG : ∀ᵐ s ∂P,0≤Y s ∧ Y s≤G s := by
    filter_upwards [hlim,hbracket,hweights] with s hs hb hw'
    have h0 : ∀ᶠ n in atTop,0≤X n s := by
      filter_upwards [hz.eventually_le hv y] with n hn
      exact (edgeDifference_bounds _ hw' horizontal x (z n) hn).1
    exact ⟨le_of_tendsto_of_tendsto tendsto_const_nhds hs h0,
      le_of_tendsto_of_tendsto hs tendsto_const_nhds hb⟩
  have hE (n : ℕ) : MeasurableSet (E n) :=
    rayWrong_measurable y _ _ (wrongSet_measurable horizontal c)
  have hnT := relativeLength_atTop hv hz y
  have hf := relative_fraction_tendsto hv hz y
  have hside' : ∀ᶠ n in atTop, if horizontal then c≤((z n).1-y.1:ℤ)/(relativeLength y (z n):ℝ)
      else ((z n).1-y.1:ℤ)/(relativeLength y (z n):ℝ)≤c := by
    cases horizontal
    · simp only [Bool.false_eq_true,if_false] at hside ⊢
      exact hf.eventually (ge_mem_nhds hside)
    · simp only [if_true] at hside ⊢
      exact hf.eventually (le_mem_nhds hside)
  have hbad : ∀ᶠ n in atTop,∀ᵐ s ∂P,G s<X n s→s∈E n := by
    filter_upwards [hz.eventually_le hv y,hnT.eventually (eventually_gt_atTop 0),hside'] with n hyz hn hs
    filter_upwards [hν.localRule] with s hupdate
    intro hlt
    by_contra! hgood
    have H := edge_upper_good s hupdate horizontal x (z n) c hyz hn hs hgood
    exact not_lt_of_ge H hlt
  have hrate : Tendsto (fun n=>K n*P.real (E n)) atTop (𝓝 0) := by
    have hc : 0<δ/(4*C*exp 1) := by positivity
    have hd : 0<δ^2/8 := by positivity
    have hlimRate := (ray_error_rate (δ/(4*C*exp 1)) (δ^2/8) hc hd).comp
      ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp hnT)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlimRate
      (Eventually.of_forall fun n=>by unfold K; positivity) ?_
    filter_upwards [hnT.eventually (eventually_gt_atTop 0)] with n hn
    exact mul_le_mul_of_nonneg_left
      (actual_ray_wrong_tail μ hμ hν (wrongSet horizontal c) p C δ hC hδ hgap hm y _ hn) (by unfold K;positivity)
  have H := L1_of_rare_upper_envelope P X Y G K E hX hY hG hiY hiG hYG hE hbound hbad hrate hlim
  refine H.congr fun n=>?_
  change (∫ s, |edgeDifference (weights s) horizontal x (z n)-B (weights s) x y| ∂P) =_
  have hmF : AEStronglyMeasurable (fun ω=>|edgeDifference ω horizontal x (z n)-B ω x y|) (iid μ) :=
    (continuous_abs.measurable.comp ((edgeDifference_measurable horizontal x (z n)).sub hBm)).aestronglyMeasurable
  have Hm := integral_map hw.measurable.aemeasurable (f:=fun ω=>|edgeDifference ω horizontal x (z n)-B ω x y|)
    (by rw [hw.map_eq];exact hmF)
  rw [hw.map_eq] at Hm
  exact Hm.symm

#print axioms edge_L1_with_outer
end KpzJumpAudit
