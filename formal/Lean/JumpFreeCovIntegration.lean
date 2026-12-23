import JumpFreeTubeMass
import JumpProductCov
import JumpTubeVariance

noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace KpzJumpAudit.FiniteLPP

local instance uniformDualProbability : IsProbabilityMeasure (LPP.uniformWeights : Measure ℝᵒᵈ) :=
  inferInstanceAs (IsProbabilityMeasure LPP.uniformWeights)

def uniformCentered (w : ℝᵒᵈ) : ℝ :=
  OrderDual.ofDual w - ∫ u : ℝ,u ∂LPP.uniformWeights

theorem uniform_unit_ae : ∀ᵐ w ∂LPP.uniformWeights,w∈Icc (0:ℝ) 1 := by
  rw [←LPP.uniform_support]
  exact Measure.support_mem_ae

theorem uniform_id_integrable : Integrable (fun u : ℝ => u) LPP.uniformWeights := by
  refine Integrable.of_bound measurable_id.aestronglyMeasurable 1 ?_
  filter_upwards [uniform_unit_ae] with w hw
  simpa only [Real.norm_eq_abs,abs_of_nonneg hw.1] using hw.2

theorem uniformCentered_measurable : Measurable uniformCentered :=
  measurable_id.sub_const _

theorem uniformCentered_bound : ∀ᵐ w ∂(LPP.uniformWeights : Measure ℝᵒᵈ),|uniformCentered w|≤1 := by
  have h0 : 0≤∫ u : ℝ,u ∂LPP.uniformWeights :=
    integral_nonneg_of_ae (uniform_unit_ae.mono fun _ hw => hw.1)
  have h1 : (∫ u : ℝ,u ∂LPP.uniformWeights)≤1 :=
    (integral_mono_ae uniform_id_integrable (integrable_const 1)
      (uniform_unit_ae.mono fun _ hw => hw.2)).trans_eq (by simp)
  filter_upwards [uniform_unit_ae] with w hw
  have hw' : (OrderDual.ofDual w) ∈ Icc (0:ℝ) 1 := hw
  rw [uniformCentered,abs_le]
  constructor <;> linarith only [h0,h1,hw'.1,hw'.2]

theorem uniformCentered_mean : (∫ w,uniformCentered w ∂(LPP.uniformWeights : Measure ℝᵒᵈ))=0 := by
  unfold uniformCentered
  change (∫ w : ℝ,w-(∫ u : ℝ,u ∂LPP.uniformWeights) ∂LPP.uniformWeights)=0
  rw [integral_sub uniform_id_integrable (integrable_const _)]
  simp

theorem uniform_free_memLp (n : ℕ) (b d : ℝ) :
    MemLp (fun ω => freeScore n ω b d) 2
      (Measure.infinitePi fun _ : Site n => (LPP.uniformWeights : Measure ℝᵒᵈ)) := by
  let μ : Measure ℝᵒᵈ := LPP.uniformWeights
  letI hμ : IsProbabilityMeasure μ := uniformDualProbability
  let P : Measure (Site n → ℝᵒᵈ) := Measure.infinitePi fun _ : Site n => μ
  letI hP : IsProbabilityMeasure P := inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi fun _ : Site n => μ))
  change MemLp (fun ω => freeScore n ω b d) 2 P
  refine MemLp.of_bound (freeScore_measurable n b d).aestronglyMeasurable
    ((n:ℝ)*(1+|b|+|d|)) ?_
  filter_upwards [@bounded_weights_ae n μ hμ uniform_unit_ae] with ω hω
  rw [Real.norm_eq_abs]
  exact free_abs_bound n ω b d hω

/-- Exact integrated free-path resampling reward equals twice the
covariance with a centered Uniform site in the original finite iid field. -/
theorem integral_freeCovReward (n : ℕ) (b d : ℝ) (v : Site n) :
    let P := Measure.infinitePi fun _ : Site n => (LPP.uniformWeights : Measure ℝᵒᵈ)
    Integrable (fun ω => freeCovReward n b d ω v) P ∧
    (∫ ω,freeCovReward n b d ω v ∂P)=
      2*(∫ ω,freeScore n ω b d*uniformCentered (ω v) ∂P) := by
  let μ : Measure ℝᵒᵈ := LPP.uniformWeights
  letI hμ : IsProbabilityMeasure μ := uniformDualProbability
  let P := Measure.infinitePi fun _ : Site n => μ
  letI hP : IsProbabilityMeasure P := inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi fun _ : Site n => μ))
  let F (ω : Site n → ℝᵒᵈ) := freeScore n ω b d
  let g := uniformCentered
  let G (z : (Site n → ℝᵒᵈ) × ℝᵒᵈ) := freeCovProduct n b d z.1 v (OrderDual.ofDual z.2)
  have hF : MemLp F 2 P := uniform_free_memLp n b d
  have hg : MemLp g 2 μ := MemLp.of_bound uniformCentered_measurable.aestronglyMeasurable 1
    (uniformCentered_bound.mono fun _ h => by simpa only [Real.norm_eq_abs] using h)
  have hgv : MemLp (fun ω : Site n → ℝᵒᵈ => g (ω v)) 2 P :=
    hg.comp_measurePreserving (measurePreserving_eval_infinitePi (fun _ : Site n => μ) v)
  have hd : Integrable (fun ω => F ω*g (ω v)) P := hF.integrable_mul hgv
  have hEq : G = fun z => (F (Function.update z.1 v z.2)-F z.1)*(g z.2-g (z.1 v)) := by
    funext z
    unfold G F g freeCovProduct uniformCentered
    simp only [OrderDual.toDual_ofDual]
    ring
  have hGm : Measurable G := by
    rw [hEq]
    have hupdate : Measurable (fun z : (Site n → ℝᵒᵈ) × ℝᵒᵈ => Function.update z.1 v z.2) := by
      apply Measurable.of_eval
      intro w
      by_cases h : w=v
      · subst w; simpa only [Function.update_self] using (measurable_snd : Measurable (Prod.snd : (Site n → ℝᵒᵈ) × ℝᵒᵈ → ℝᵒᵈ))
      · simp only [Function.update_of_ne h]
        exact (measurable_pi_apply w).comp measurable_fst
    have hgvmeas : Measurable (fun z : (Site n → ℝᵒᵈ) × ℝᵒᵈ => g (z.1 v)) :=
      uniformCentered_measurable.comp ((measurable_pi_apply v).comp measurable_fst)
    exact (((freeScore_measurable n b d).comp hupdate).sub ((freeScore_measurable n b d).comp measurable_fst)).mul
      ((uniformCentered_measurable.comp measurable_snd).sub hgvmeas)
  let M := (n:ℝ)*(1+|b|+|d|)
  have hG : Integrable G (P.prod μ) := by
    refine Integrable.of_bound hGm.aestronglyMeasurable (2*M) ?_
    have hp := (measurePreserving_fst (μ := P) (ν := μ)).quasiMeasurePreserving.ae
      (bounded_weights_ae n μ uniform_unit_ae)
    have hu := (measurePreserving_snd (μ := P) (ν := μ)).quasiMeasurePreserving.ae uniform_unit_ae
    filter_upwards [hp,hu] with z hz hu
    have hu' : OrderDual.ofDual z.2∈Icc (0:ℝ) 1 := hu
    have hupdate (w : Site n) : 0≤OrderDual.ofDual (Function.update z.1 v z.2 w) ∧
      OrderDual.ofDual (Function.update z.1 v z.2 w)≤1 := by
      by_cases hw : w=v
      · subst w; simpa only [Function.update_self] using (show 0≤OrderDual.ofDual z.2 ∧ OrderDual.ofDual z.2≤1 from hu')
      · simpa only [Function.update_of_ne hw] using hz w
    have h1 := free_abs_bound n (Function.update z.1 v z.2) b d hupdate
    have h2 := free_abs_bound n z.1 b d hz
    have h3 : |OrderDual.ofDual z.2-OrderDual.ofDual (z.1 v)|≤1 := by
      rw [abs_le]
      exact ⟨by linarith only [hu'.1,(hz v).2],by linarith only [hu'.2,(hz v).1]⟩
    change ‖(F (Function.update z.1 v z.2)-F z.1)*(OrderDual.ofDual z.2-OrderDual.ofDual (z.1 v))‖≤2*M
    rw [Real.norm_eq_abs,abs_mul]
    have h4 := (abs_sub (F (Function.update z.1 v z.2)) (F z.1)).trans (add_le_add h1 h2)
    have h5 := mul_le_mul h4 h3 (abs_nonneg _) (by unfold M; positivity : 0≤M+M)
    linarith only [h5]
  refine ⟨hG.integral_prod_left,?_⟩
  change (∫ ω,∫ u,G (ω,u) ∂μ ∂P)=2*(∫ ω,F ω*g (ω v) ∂P)
  rw [←integral_prod _ hG,hEq]
  have hcov := product_resampling_covariance μ v F g (hF.integrable one_le_two) (hg.integrable one_le_two) hd
  simpa only [show (∫ u,g u ∂μ)=0 from uniformCentered_mean,mul_zero,sub_zero] using hcov

#print axioms integral_freeCovReward
end KpzJumpAudit.FiniteLPP
