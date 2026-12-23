import JumpMixingApprox
import Mathlib.MeasureTheory.Function.UniformIntegrable

noncomputable section
open Classical MeasureTheory Set ProbabilityTheory Filter Topology LPP LPP.LowerTail
open scoped ENNReal
namespace KpzJumpAudit

theorem halfTurn_invol (z : Site) (ω : FieldΩ) : halfTurn z (halfTurn z ω)=ω := by
  funext i
  change halfTurn z ω (z-i)=ω i
  exact halfTurn_apply_sub z ω i

theorem halfTurn_small_event (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (g : FieldΩ→ℝ) (hg : Integrable g (iid μ)) (ε : ℝ) (hε : 0<ε) :
    ∃ δ : ℝ≥0∞, 0<δ ∧ ∀ (z : Site) (A : Set FieldΩ), MeasurableSet A → (iid μ) A≤δ →
      (∫ ω,A.indicator (fun x=>|g (halfTurn z x)|) ω ∂iid μ)≤ε := by
  let P := iid μ
  obtain ⟨δ,hδ,H⟩ := (memLp_one_iff_integrable.mpr hg).eLpNorm_indicator_le (by rfl)
    (by simp) (ε:=ENNReal.ofReal ε) (by simp [hε])
  refine ⟨δ,hδ,?_⟩
  intro z A hA hPA
  let B := halfTurn z ⁻¹' A
  have hs : MeasurableSet B := (iid_halfTurn μ z).measurable hA
  have hB : P B=P A := (iid_halfTurn μ z).measure_preimage hA.nullMeasurableSet
  have hN := H B hs.nullMeasurableSet (hB.trans_le hPA)
  have hiB := hg.indicator hs
  rw [eLpNorm_one_eq_lintegral_eNorm hiB.aestronglyMeasurable,
    ←ofReal_integral_norm_eq_lintegral_eNorm hiB] at hN
  have hn := ENNReal.toReal_mono ENNReal.ofReal_ne_top hN
  rw [ENNReal.toReal_ofReal (integral_nonneg fun _=>norm_nonneg _),ENNReal.toReal_ofReal hε.le] at hn
  have he : (fun ω=>A.indicator (fun x=>|g (halfTurn z x)|) ω)=
      (fun ω=>‖B.indicator g (halfTurn z ω)‖) := by
    funext ω
    have he' : halfTurn z ω∈B ↔ ω∈A := by
      change halfTurn z (halfTurn z ω)∈A ↔ ω∈A
      rw [halfTurn_invol]
    by_cases ha : ω∈A
    · simp [ha,he'.2 ha,Real.norm_eq_abs]
    · have hna : halfTurn z ω∉B := fun h=>ha (he'.1 h)
      simp [ha,hna]
  rw [he,integral_halfTurn_comp μ z hiB.norm.aestronglyMeasurable]
  exact hn

/-- Changing a uniformly bounded test by o_P(1) costs o(1) against a
moving iid reflected copy of any integrable observable. -/
theorem moving_test_abs_L1 (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (z : ℕ→Site) (g : FieldΩ→ℝ) (hg : Integrable g (iid μ))
    (f : ℕ→FieldΩ→ℝ) (a : FieldΩ→ℝ)
    (hf : ∀ n,Measurable (f n)) (ha : Measurable a)
    {C : ℝ} (hC : 0≤C) (hbf : ∀ n ω,|f n ω|≤C) (hba : ∀ ω,|a ω|≤C)
    (hprob : TendstoInMeasure (iid μ) f atTop a) :
    Tendsto (fun n=>∫ ω,|(f n ω-a ω)*g (halfTurn (z n) ω)| ∂iid μ) atTop (𝓝 0) := by
  let P := iid μ
  apply Metric.tendsto_nhds.2
  intro ε hε
  let L := ∫ ω,|g ω| ∂P
  have hL : 0≤L := integral_nonneg fun _=>abs_nonneg _
  let η := ε/(4*(L+1))
  let τ := ε/(4*(2*C+1))
  have hη : 0<η := by dsimp [η]; positivity
  have hτ : 0<τ := by dsimp [τ]; positivity
  obtain ⟨δ,hδ,H⟩ := halfTurn_small_event μ g hg τ hτ
  let A n : Set FieldΩ := {ω | η≤|f n ω-a ω|}
  have hA (n : ℕ) : MeasurableSet (A n) := measurableSet_le measurable_const (continuous_abs.measurable.comp ((hf n).sub ha))
  have hsmall : Tendsto (fun n=>P (A n)) atTop (𝓝 0) := by
    simpa [P,A,Real.norm_eq_abs] using (tendstoInMeasure_iff_norm.mp hprob η hη)
  filter_upwards [hsmall.eventually (eventually_lt_nhds hδ)] with n hn
  let r := halfTurn (z n)
  have hdiff (ω : FieldΩ) : |f n ω-a ω|≤2*C := by
    linarith [(abs_sub _ _).trans (add_le_add (hbf n ω) (hba ω))]
  have hi := integ_halfTurn_comp μ (z n) hg
  have hi' := bounded_mul_integrable ((hf n).sub ha) hi (by positivity : 0≤2*C) hdiff
  have hiA : Integrable ((A n).indicator (fun ω=>|g (r ω)|)) P := hi.abs.indicator (hA n)
  have hpoint (ω : FieldΩ) : |(f n ω-a ω)*g (r ω)|≤
      η*|g (r ω)|+(2*C)*(A n).indicator (fun x=>|g (r x)|) ω := by
    rw [abs_mul]
    by_cases h : ω∈A n
    · rw [indicator_of_mem h]
      exact (mul_le_mul_of_nonneg_right (hdiff ω) (abs_nonneg _)).trans (le_add_of_nonneg_left (mul_nonneg hη.le (abs_nonneg _)))
    · rw [indicator_of_notMem h,mul_zero,add_zero]
      have hx : |f n ω-a ω|≤η := le_of_lt (lt_of_not_ge h)
      exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
  have hbnd := integral_mono hi'.abs ((hi.abs.const_mul η).add (hiA.const_mul (2*C))) hpoint
  change (∫ ω,|(f n ω-a ω)*g (r ω)| ∂P)≤
    ∫ ω,η*|g (r ω)|+(2*C)*(A n).indicator (fun x=>|g (r x)|) ω ∂P at hbnd
  rw [integral_add (hi.abs.const_mul η) (hiA.const_mul (2*C)),integral_const_mul,integral_const_mul,
    integral_halfTurn_comp μ (z n) hg.abs.aestronglyMeasurable] at hbnd
  have he := H (z n) (A n) (hA n) hn.le
  have hr : η*L+(2*C)*τ<ε := by
    have hb1 : η*L≤ε/4 := by
      have heq : η*(L+1)=ε/4 := by dsimp [η]; field_simp
      nlinarith
    have hb2 : (2*C)*τ≤ε/4 := by
      have heq : τ*(2*C+1)=ε/4 := by dsimp [τ]; field_simp
      nlinarith
    linarith
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg fun _=>abs_nonneg _)]
  exact (hbnd.trans (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left he (show 0≤2*C by positivity)))).trans_lt hr

#print axioms halfTurn_small_event
#print axioms moving_test_abs_L1
end KpzJumpAudit
