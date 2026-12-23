import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.Constructions.Pi

noncomputable section
open MeasureTheory
namespace KpzJumpAudit

/-- Replacing a chosen coordinate by the fresh last coordinate and storing
its old value in the last coordinate is exactly a permutation of the
independent product law. -/
theorem swap_preserving {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] (v : ι) :
    MeasurePreserving (fun z : (ι → α) × α => (Function.update z.1 v z.2,z.1 v))
      ((Measure.infinitePi fun _ : ι => μ).prod μ)
      ((Measure.infinitePi fun _ : ι => μ).prod μ) := by
  classical
  rw [Measure.infinitePi_eq_pi]
  let e := MeasurableEquiv.piOptionEquivProd (fun _ : Option ι => α)
  let p : Option ι ≃ Option ι := Equiv.swap (some v) none
  let f := MeasurableEquiv.piCongrLeft (fun _ : Option ι => α) p
  have hE : MeasurePreserving e.symm ((Measure.pi fun _ : ι => μ).prod μ)
      (Measure.pi fun _ : Option ι => μ) :=
    ⟨e.symm.measurable, Measure.pi_map_piOptionEquivProd (fun _ : Option ι => μ)⟩
  have hF : MeasurePreserving f (Measure.pi fun _ : Option ι => μ)
      (Measure.pi fun _ : Option ι => μ) := measurePreserving_piCongrLeft (fun _ : Option ι => μ) p
  have h := (hE.symm e.symm).comp (hF.comp hE)
  convert h using 1
  funext z
  apply Prod.ext
  · funext i
    change Function.update z.1 v z.2 i = (f (e.symm z)) (some i)
    by_cases hi : i = v
    · subst i
      have hpi : p none = some v := Equiv.swap_apply_right _ _
      rw [← hpi]
      rw [MeasurableEquiv.piCongrLeft_apply_apply]
      exact Function.update_self _ _ _
    · have hpi : p (some i) = some i := by
        apply Equiv.swap_apply_of_ne_of_ne
        · exact fun he => hi (Option.some.inj he)
        · simp
      conv_rhs => rw [← hpi, MeasurableEquiv.piCongrLeft_apply_apply]
      exact Function.update_of_ne hi _ _
  · change z.1 v = (f (e.symm z)) none
    have hpi : p (some v) = none := Equiv.swap_apply_left _ _
    rw [← hpi, MeasurableEquiv.piCongrLeft_apply_apply]
    rfl

#print axioms swap_preserving
end KpzJumpAudit
