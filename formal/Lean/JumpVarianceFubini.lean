import JumpVarianceTriangle
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LocallyIntegrable
noncomputable section
open MeasureTheory Set
namespace KpzJumpAudit

theorem varianceTriangle_integrable (x : ℝ) : Integrable (varianceTriangle x) volume := by
  by_cases hx : 0≤x
  · rw [varianceTriangle_pos x hx,integrable_indicator_iff measurableSet_Icc]
    exact ContinuousOn.integrableOn_compact isCompact_Icc (by fun_prop)
  · rw [varianceTriangle_neg x (le_of_not_ge hx),integrable_indicator_iff measurableSet_Ioc]
    exact (ContinuousOn.integrableOn_compact isCompact_Icc (by fun_prop :
      ContinuousOn (fun s : ℝ => -s-x) (Icc 0 (-x)))).mono_set Ioc_subset_Icc_self

theorem measurable_varianceTriangle {Ω : Type*} [MeasurableSpace Ω]
    {X : Ω → ℝ} (hX : Measurable X) :
    Measurable (fun z : Ω × ℝ => varianceTriangle (X z.1) z.2) := by
  unfold varianceTriangle
  refine ((measurable_const.max (measurable_snd.add (hX.comp measurable_fst))).sub
    (measurable_const.max measurable_snd)).sub ?_
  exact Measurable.ite (measurableSet_lt measurable_const measurable_snd) (hX.comp measurable_fst) measurable_const

theorem varianceTriangle_prod_integrable {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → ℝ) (hX : Measurable X)
    (hX2 : Integrable (fun ω => X ω ^ 2) P) :
    Integrable (fun z : Ω × ℝ => varianceTriangle (X z.1) z.2) (P.prod volume) := by
  apply (integrable_prod_iff (measurable_varianceTriangle hX).aestronglyMeasurable).mpr
  refine ⟨Filter.Eventually.of_forall fun ω => varianceTriangle_integrable (X ω),?_⟩
  have he : (fun ω => ∫ s, ‖varianceTriangle (X ω) s‖) = fun ω => X ω^2/2 := by
    ext ω
    simp_rw [Real.norm_of_nonneg (varianceTriangle_nonneg (X ω) _)]
    exact varianceTriangle_integral (X ω)
  rw [he]
  exact hX2.div_const 2

/-- The nonnegative triangle correction justifies the variance integral
by Fubini, without exchanging two divergent positive-part integrals. -/
theorem varianceTriangle_average {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → ℝ) (hX : Measurable X)
    (hX2 : Integrable (fun ω => X ω ^ 2) P) :
    (∫ s : ℝ, ∫ ω, varianceTriangle (X ω) s ∂P)=(∫ ω, X ω^2 ∂P)/2 := by
  have H := integral_integral_swap (f := fun ω s => varianceTriangle (X ω) s) (varianceTriangle_prod_integrable P X hX hX2)
  rw [←H]
  simp_rw [varianceTriangle_integral]
  exact integral_div _ _

#print axioms varianceTriangle_average
end KpzJumpAudit
