import JumpPathBridgeReverse
import JumpMonge
import LPP.Landscape.ActualShape

noncomputable section
open MeasureTheory Set LPP.Shape
namespace KpzJumpAudit.FiniteLPP

theorem endpointMean_eq_shape_mean (n : ℕ) (y : Fin (n+1))
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : LPP.ConditionB μ) (b d : ℝ) :
    endpointMean n y (μ : Measure ℝᵒᵈ) b d =
      meanPassage μ (latticeEndpoint_nonneg n y)-b*n-d*y.val := by
  letI hd : IsProbabilityMeasure (μ : Measure ℝᵒᵈ) := inferInstanceAs (IsProbabilityMeasure μ)
  have hp := latticeRead_law n μ
  unfold endpointMean
  have hmap := integral_map_of_stronglyMeasurable (μ := LPP.iid μ)
    hp.measurable (endpoint_score_measurable y b d).stronglyMeasurable
  rw [hp.map_eq] at hmap
  rw [hmap]
  simp_rw [endpointScore_eq_upstream,LPP.arrival_eq_passage]
  let V := LPP.iid μ
  let F := fun ω => LPP.passage ω (latticeEndpoint_nonneg n y)
  let G := fun ω : LPP.Site → ℝ => ω (latticeEndpoint n y)
  let H := fun ω : LPP.Site → ℝ => ω 0
  have hf : Integrable F V := hμ.integrable_passage _
  have eval_int (z : LPP.Site) : Integrable (fun ω : LPP.Site → ℝ => ω z) V := by
    refine Integrable.of_bound (measurable_pi_apply z).aestronglyMeasurable 1 ?_
    filter_upwards [hμ.ae_weights] with ω hω
    rw [Real.norm_eq_abs,abs_of_nonneg (hω z).1]
    exact (hω z).2
  have eval_mean (z : LPP.Site) : (∫ ω : LPP.Site → ℝ,ω z ∂V)=(∫ x,x ∂μ) := by
    have h := measurePreserving_eval_infinitePi (fun _ : LPP.Site => μ) z
    have hm := integral_map_of_stronglyMeasurable (μ := V) h.measurable (f := id)
      measurable_id.stronglyMeasurable
    change (∫ y, id y ∂Measure.map (Function.eval z) (Measure.infinitePi (fun _ : LPP.Site => μ))) = _ at hm
    rw [h.map_eq] at hm
    exact hm.symm
  change (∫ ω,F ω+G ω-H ω-b*n-d*y.val ∂V)=_
  have hG : Integrable G V := eval_int _
  have hH : Integrable H V := eval_int _
  have hFG : Integrable (fun ω => F ω+G ω) V := hf.add hG
  have hFGH : Integrable (fun ω => F ω+G ω-H ω) V := hFG.sub hH
  have hFGHb : Integrable (fun ω => F ω+G ω-H ω-b*n) V := hFGH.sub (integrable_const _)
  rw [integral_sub hFGHb (integrable_const (d*y.val)),
    integral_sub hFGH (integrable_const (b*n)),
    integral_sub hFG hH,integral_add hf hG]
  have hGm : (∫ ω,G ω ∂V)=(∫ x,x ∂μ) := eval_mean _
  have hHm : (∫ ω,H ω ∂V)=(∫ x,x ∂μ) := eval_mean _
  rw [hGm,hHm]
  simp [meanPassage,F,V]

/-- The converse shape-comparison ingredient: actual single-endpoint
negative mean exceeds the supporting-plane shape deficit. -/
theorem negativeMean_ge_deficit (n : ℕ) (hn : 0<n) (y : Fin (n+1))
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : LPP.ConditionB μ) (d : ℝ) :
    (n:ℝ)*(LPP.Landscape.intercept (simplex μ) d+d*(y.val/(n:ℝ))-
      simplex μ (y.val/(n:ℝ)))≤
      endpointNegMean n y (μ : Measure ℝᵒᵈ) (LPP.Landscape.intercept (simplex μ) d) d := by
  letI hd : IsProbabilityMeasure (μ : Measure ℝᵒᵈ) := inferInstanceAs (IsProbabilityMeasure μ)
  let b := LPP.Landscape.intercept (simplex μ) d
  have hμ' : ∀ᵐ w ∂(μ : Measure ℝᵒᵈ),0≤OrderDual.ofDual w ∧ OrderDual.ofDual w≤1 := by
    change ∀ᵐ w ∂μ,w∈Icc (0:ℝ) 1
    rw [←hμ.support];exact Measure.support_mem_ae
  have h := integral_mono (@endpoint_integrable n y (μ : Measure ℝᵒᵈ) hd hμ' b d).neg
    (@endpoint_neg_integrable n y (μ : Measure ℝᵒᵈ) hd hμ' b d) (fun ω => le_max_right _ _)
  change (∫ x,-endpointScore y x b d ∂Measure.infinitePi (fun _ : Site n => (μ : Measure ℝᵒᵈ)))≤_ at h
  rw [integral_neg] at h
  change -endpointMean n y (μ : Measure ℝᵒᵈ) b d≤endpointNegMean n y (μ : Measure ℝᵒᵈ) b d at h
  rw [endpointMean_eq_shape_mean n y μ hμ b d] at h
  have hshape : meanPassage μ (latticeEndpoint_nonneg n y)≤g μ (latticeEndpoint_nonneg n y) := by
    simpa [expected,meanPassage] using expected_div_le_shape hμ (latticeEndpoint_nonneg n y) (n := 1) one_ne_zero
  have hr : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  have hx : (0:ℝ)≤y.val/(n:ℝ) := by positivity
  have hy : y.val/(n:ℝ)≤1 := (div_le_iff₀ (by positivity : 0<(n:ℝ))).mpr (by rw [one_mul];exact_mod_cast (Nat.le_of_lt_succ y.isLt))
  have hG := realShape_smul hμ (n:ℝ) (by positivity) (y.val/(n:ℝ),1-y.val/(n:ℝ)) ⟨hx,sub_nonneg.mpr hy⟩
  have he : (n:ℝ) • (y.val/(n:ℝ),1-y.val/(n:ℝ)) =
      (((latticeEndpoint n y).1:ℝ),((latticeEndpoint n y).2:ℝ)) := by
    unfold latticeEndpoint LPP.site
    push_cast
    apply Prod.ext <;> simp [Prod.smul_mk] <;> field_simp
  rw [he,realShape_lattice hμ _ (latticeEndpoint_nonneg n y)] at hG
  change g μ (latticeEndpoint_nonneg n y)=(n:ℝ)*simplex μ (y.val/(n:ℝ)) at hG
  change _≤endpointNegMean n y (μ : Measure ℝᵒᵈ) b d
  have h' : (n:ℝ)*(b+d*(y.val/(n:ℝ))-simplex μ (y.val/(n:ℝ)))=
      b*n+d*y.val-(n:ℝ)*simplex μ (y.val/(n:ℝ)) := by field_simp <;> ring
  rw [h',←hG]
  linarith only [hshape,h]

#print axioms endpointMean_eq_shape_mean
#print axioms negativeMean_ge_deficit
end KpzJumpAudit.FiniteLPP
