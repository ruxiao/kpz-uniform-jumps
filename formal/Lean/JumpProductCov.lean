import JumpSwapLaw
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Ring

noncomputable section
open MeasureTheory
namespace KpzJumpAudit

/-- Exact one-coordinate covariance in the full independent environment.
This step does not assume a maximizer independent of the weights. -/
theorem product_resampling_covariance {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] (v : ι)
    (F : (ι → α) → ℝ) (g : α → ℝ)
    (hF : Integrable F (Measure.infinitePi fun _ : ι => μ))
    (hg : Integrable g μ)
    (hdiag : Integrable (fun ω => F ω * g (ω v)) (Measure.infinitePi fun _ : ι => μ)) :
    (∫ z : (ι → α) × α,
      (F (Function.update z.1 v z.2)-F z.1)*(g z.2-g (z.1 v))
        ∂(Measure.infinitePi fun _ : ι => μ).prod μ) =
      2*((∫ ω,F ω*g (ω v) ∂(Measure.infinitePi fun _ : ι => μ)) -
        (∫ ω,F ω ∂(Measure.infinitePi fun _ : ι => μ))*(∫ u,g u ∂μ)) := by
  let P := Measure.infinitePi fun _ : ι => μ
  let Q := P.prod μ
  let σ (z : (ι → α) × α) := (Function.update z.1 v z.2,z.1 v)
  let A (z : (ι → α) × α) := F z.1 * g (z.1 v)
  let B (z : (ι → α) × α) := F z.1 * g z.2
  have hS : MeasurePreserving σ Q Q := swap_preserving μ v
  have hA : Integrable A Q := hdiag.comp_fst μ
  have hB : Integrable B Q := hF.mul_prod hg
  have hSA : Integrable (A ∘ σ) Q := (hS.integrable_comp hA.aestronglyMeasurable).mpr hA
  have hSB : Integrable (B ∘ σ) Q := (hS.integrable_comp hB.aestronglyMeasurable).mpr hB
  have hmap (H : (ι → α) × α → ℝ) (hH : Integrable H Q) :
      (∫ z, H (σ z) ∂Q) = ∫ z,H z ∂Q := by
    have he := integral_map (μ := Q) (f := H) hS.measurable.aemeasurable
      (by rw [hS.map_eq]; exact hH.aestronglyMeasurable)
    simpa only [hS.map_eq] using he.symm
  have hab : (∫ z,A z ∂Q) = ∫ ω,F ω*g (ω v) ∂P := by
    have he := integral_fun_fst (μ := P) (ν := μ) (fun ω => F ω*g (ω v))
    simpa only [A,Q,probReal_univ,one_smul] using he
  have hbb : (∫ z,B z ∂Q) = (∫ ω,F ω ∂P)*(∫ u,g u ∂μ) :=
    integral_prod_mul (μ := P) (ν := μ) F g
  have hEq : (fun z : (ι → α) × α => (F (Function.update z.1 v z.2)-F z.1)*(g z.2-g (z.1 v))) =
      fun z => (A ∘ σ) z-(B ∘ σ) z-B z+A z := by
    funext z
    simp only [A,B,σ,Function.comp_def,Function.update_self]
    ring
  change (∫ z,(F (Function.update z.1 v z.2)-F z.1)*(g z.2-g (z.1 v)) ∂Q) = _
  rw [hEq]
  change (∫ z,((A ∘ σ)-(B ∘ σ)-B+A) z ∂Q) = _
  rw [integral_add' ((hSA.sub hSB).sub hB) hA,
    integral_sub' (hSA.sub hSB) hB,integral_sub' hSA hSB]
  rw [show (∫ z,(A ∘ σ) z ∂Q) = ∫ z,A z ∂Q from hmap A hA,
      show (∫ z,(B ∘ σ) z ∂Q) = ∫ z,B z ∂Q from hmap B hB,hab,hbb]
  change _ = 2*((∫ ω,F ω*g (ω v) ∂P)-(∫ ω,F ω ∂P)*(∫ u,g u ∂μ))
  ring

#print axioms product_resampling_covariance
end KpzJumpAudit
