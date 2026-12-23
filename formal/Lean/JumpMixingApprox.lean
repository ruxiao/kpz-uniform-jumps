import JumpSimpleMixing
import Mathlib.MeasureTheory.Integral.DominatedConvergence

noncomputable section
open Classical MeasureTheory Set ProbabilityTheory Filter Topology LPP LPP.LowerTail
namespace KpzJumpAudit

theorem bounded_mul_integrable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω→ℝ} (hf : Measurable f) (hg : Integrable g P)
    {C : ℝ} (hC : 0≤C) (hb : ∀ ω, |f ω|≤C) :
    Integrable (fun ω=>f ω*g ω) P := by
  apply (hg.abs.const_mul C).mono' (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable)
  exact Eventually.of_forall fun w => by
    change ‖f w*g w‖≤C*|g w|
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_right (hb w) (abs_nonneg _)

theorem abs_integral_weighted_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω→ℝ} (hf : Measurable f) (hg : Integrable g P)
    {C : ℝ} (hC : 0≤C) (hb : ∀ ω, |f ω|≤C) :
    |∫ ω,f ω*g ω ∂P|≤C*(∫ ω,|g ω| ∂P) := by
  rw [←integral_const_mul]
  calc
    _ ≤ ∫ ω,|f ω*g ω| ∂P := abs_integral_le_integral_abs
    _ ≤ _ := integral_mono (bounded_mul_integrable hf hg hC hb).abs (hg.abs.const_mul C)
      (fun ω=>by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hb ω) (abs_nonneg _))

theorem integrable_bounded_test {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {f : Ω→ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ ω, |f ω|≤C) : Integrable f P := by
  apply (integrable_const C).mono' hf.aestronglyMeasurable
  exact Eventually.of_forall fun ω=>by simpa [Real.norm_eq_abs] using hb ω

theorem abs_expectation_le_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Ω→ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ ω, |f ω|≤C) :
    |∫ ω,f ω ∂P|≤C := by
  calc
    _ ≤ ∫ ω,|f ω| ∂P := abs_integral_le_integral_abs
    _ ≤ ∫ _,C ∂P := integral_mono (integrable_bounded_test hf hb).abs (integrable_const C) hb
    _ = C := by simp

theorem uniform_approx_tendsto {X : Type*} [PseudoMetricSpace X]
    {F : ℕ→X} {y : X} (h : ∀ ε>0,∃ G : ℕ→X,∃ w : X,
       Tendsto G atTop (𝓝 w) ∧ (∀ n,dist (F n) (G n)<ε) ∧ dist w y<ε) :
    Tendsto F atTop (𝓝 y) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  obtain ⟨G,w,hg,hFG,hwy⟩ := h (ε/3) (by positivity)
  filter_upwards [Metric.tendsto_nhds.1 hg (ε/3) (by positivity)] with n hn
  calc
    dist (F n) y ≤ dist (F n) (G n)+dist (G n) w+dist w y :=
      (dist_triangle (F n) (G n) y).trans (by linarith [dist_triangle (G n) w y])
    _ < ε := by linarith [hFG n]

theorem integral_halfTurn_comp (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (z : Site) {g : FieldΩ→ℝ} (hg : AEStronglyMeasurable g (iid μ)) :
    (∫ ω,g (halfTurn z ω) ∂iid μ)=(∫ ω,g ω ∂iid μ) := by
  have H := iid_halfTurn μ z
  have hm : AEStronglyMeasurable g (Measure.map (halfTurn z) (iid μ)) := H.map_eq.symm ▸ hg
  rw [←integral_map H.measurable.aemeasurable hm,H.map_eq]

theorem integ_halfTurn_comp (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (z : Site) {g : FieldΩ→ℝ} (hg : Integrable g (iid μ)) :
    Integrable (fun ω=>g (halfTurn z ω)) (iid μ) :=
  ((iid_halfTurn μ z).integrable_comp hg.aestronglyMeasurable).mpr hg

theorem right_mixing_error (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (f g h : FieldΩ→ℝ) (hf : Measurable f) (hg : Integrable g (iid μ)) (hh : Integrable h (iid μ))
    {C : ℝ} (hC : 0≤C) (hb : ∀ ω,|f ω|≤C) (z : Site) :
    |(∫ ω,f ω*g (halfTurn z ω) ∂iid μ)-(∫ ω,f ω*h (halfTurn z ω) ∂iid μ)|≤
      C*(∫ ω,|g ω-h ω| ∂iid μ) := by
  rw [←integral_sub (bounded_mul_integrable hf (integ_halfTurn_comp μ z hg) hC hb)
    (bounded_mul_integrable hf (integ_halfTurn_comp μ z hh) hC hb)]
  simp_rw [←mul_sub]
  have H := abs_integral_weighted_le hf (integ_halfTurn_comp μ z (hg.sub hh)) hC hb
  rw [integral_halfTurn_comp μ z (hg.sub hh).abs.aestronglyMeasurable] at H
  exact H

theorem left_mixing_error (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (f g h : FieldΩ→ℝ) (hf : Integrable f (iid μ)) (hg : Integrable g (iid μ)) (hh : Measurable h)
    {C : ℝ} (hC : 0≤C) (hb : ∀ ω,|h ω|≤C) (z : Site) :
    |(∫ ω,f ω*h (halfTurn z ω) ∂iid μ)-(∫ ω,g ω*h (halfTurn z ω) ∂iid μ)|≤
      C*(∫ ω,|f ω-g ω| ∂iid μ) := by
  simp_rw [mul_comm _ (h (halfTurn z _))]
  let k : FieldΩ→ℝ := fun ω=>h (halfTurn z ω)
  change |(∫ ω,k ω*f ω ∂iid μ)-(∫ ω,k ω*g ω ∂iid μ)|≤_
  have hk : Measurable k := hh.comp (iid_halfTurn μ z).measurable
  have hkb : ∀ ω,|k ω|≤C := fun w=>hb _
  rw [←integral_sub (bounded_mul_integrable hk hf hC hkb)
    (bounded_mul_integrable hk hg hC hkb)]
  simp_rw [←mul_sub]
  exact abs_integral_weighted_le hk (hf.sub hg) hC hkb

theorem expectation_product_error {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g h : Ω→ℝ} (hg : Integrable g P) (hh : Integrable h P)
    {C : ℝ} (hC : 0≤C) (hb : |∫ ω,f ω ∂P|≤C) :
    |(∫ ω,f ω ∂P)*(∫ ω,g ω ∂P)-(∫ ω,f ω ∂P)*(∫ ω,h ω ∂P)|≤C*(∫ ω,|g ω-h ω| ∂P) := by
  rw [←mul_sub,abs_mul,←integral_sub hg hh]
  exact mul_le_mul hb abs_integral_le_integral_abs (abs_nonneg _) hC

#print axioms uniform_approx_tendsto
#print axioms right_mixing_error
end KpzJumpAudit
