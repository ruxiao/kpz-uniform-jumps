import JumpAncestorIntegerStationary

noncomputable section
open Classical MeasureTheory Set
namespace KpzJumpAudit

/-- All origin survival probabilities are equal under the actual iid
array and the spatially stationary reanchored input law. -/
theorem iid_ancestor_survival_shift (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (ρ : Measure AncInput) [IsProbabilityMeasure ρ]
    (hρ : ∀ a : ℤ,MeasurePreserving (inputShift a) ρ ρ) (b d : ℝ) (n : ℕ)
    (y : ℤ) :
    let P := ρ.prod (Measure.infinitePi (fun _ : ℕ×ℤ=>μ))
    P.real {s | ∃ x,stateAncestor b d n s x=y} =
      P.real {s | ∃ x,stateAncestor b d n s x=0} := by
  dsimp only
  let P := ρ.prod (Measure.infinitePi (fun _ : ℕ×ℤ=>μ))
  let A := stateAncestor b d n
  let F : Set AncState := {s | ∃ x,A s x=0}
  have hF : MeasurableSet F := by
    have he : F=⋃ x : ℤ,{s | A s x=0} := by ext s;simp [F]
    rw [he]
    exact MeasurableSet.iUnion fun x=>measurableSet_eq_fun (stateAncestor_measurable b d n x) measurable_const
  let f := Prod.map (inputShift y) (noiseShift y)
  have hf : MeasurePreserving f P P := (hρ y).prod (noiseShift_preserving μ y)
  have hpre : f ⁻¹' F={s | ∃ x,A s x=y} := by
    ext s
    change (∃ x,A (f s) x=0) ↔ ∃ x,A s x=y
    constructor
    · rintro ⟨x,hx⟩
      have H := stateAncestor_shift b d n s y x
      change A (f s) x+y=A s (x+y) at H
      exact ⟨x+y,by omega⟩
    · rintro ⟨x,hx⟩
      have H := stateAncestor_shift b d n s y (x-y)
      change A (f s) (x-y)+y=A s (x-y+y) at H
      rw [sub_add_cancel] at H
      exact ⟨x-y,by omega⟩
  rw [←hpre]
  exact congrArg ENNReal.toReal (hf.measure_preimage hF.nullMeasurableSet)

#print axioms iid_ancestor_survival_shift
end KpzJumpAudit
