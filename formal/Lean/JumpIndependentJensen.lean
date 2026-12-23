import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.IdentDistrib
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section
open MeasureTheory ProbabilityTheory
namespace KpzJumpAudit

/-- The independent-copy comparison used in §14. No assumption of
normal, symmetric or bounded random variables. -/
theorem independent_copy_L1 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X Y : Ω → ℝ)
    (hX : Measurable X) (hY : Measurable Y) (hiX : Integrable X P) (hiY : Integrable Y P)
    (hind : IndepFun X Y P) (hid : IdentDistrib X Y P P) :
    (∫ s,|X s-(∫ t,X t ∂P)| ∂P)≤∫ s,|X s-Y s| ∂P := by
  let M := P.map X
  letI hM : IsProbabilityMeasure M := ⟨by change P.map X Set.univ=1; rw [Measure.map_apply hX MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩
  have hi : Integrable (fun x : ℝ => x) M :=
    (integrable_map_measure measurable_id.aestronglyMeasurable hX.aemeasurable).2 hiX
  let m := ∫ x : ℝ,x ∂M
  have hm : m=∫ s,X s ∂P := integral_map hX.aemeasurable measurable_id.aestronglyMeasurable
  let f : ℝ × ℝ → ℝ := fun x => |x.1-x.2|
  have hf : Measurable f := continuous_abs.measurable.comp (measurable_fst.sub measurable_snd)
  have hif : Integrable f (M.prod M) := ((hi.comp_fst M).sub (hi.comp_snd M)).abs
  have hpt (x : ℝ) : |x-m|≤∫ y,|x-y| ∂M := by
    have H := norm_integral_le_integral_norm (μ:=M) (fun y : ℝ => x-y)
    rw [integral_sub (integrable_const _) hi,integral_const,probReal_univ,one_smul] at H
    simpa only [Real.norm_eq_abs] using H
  have hInt : (∫ x,|x-m| ∂M)≤∫ x,∫ y,|x-y| ∂M ∂M :=
    integral_mono ((hi.sub (integrable_const _)).abs) hif.integral_prod_left hpt
  have hleft : (∫ x,|x-m| ∂M)=∫ s,|X s-m| ∂P :=
    integral_map hX.aemeasurable (continuous_abs.measurable.comp (measurable_id.sub measurable_const)).aestronglyMeasurable
  have hright : (∫ x,f x ∂(M.prod M))=∫ s,|X s-Y s| ∂P := by
    have he := hind.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable
    rw [←hid.map_eq] at he
    rw [←he]
    exact integral_map (hX.prodMk hY).aemeasurable hf.aestronglyMeasurable
  rw [←integral_prod f hif] at hInt
  rw [hleft,hright,hm] at hInt
  exact hInt

#print axioms independent_copy_L1
end KpzJumpAudit
