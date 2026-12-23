import JumpAncestorMassProbability

noncomputable section
open Classical MeasureTheory Set Finset
namespace KpzJumpAudit
variable {Ω : Type*} [MeasurableSpace Ω]

/-- A good confinement event guarantees at least one surviving origin
in its deterministic start interval. By translation-stationary survival
and a finite union bound, the survival rate is bounded below by its
inverse width, without assuming independent ancestors. -/
theorem ancestor_survival_lower (μ : Measure Ω) [IsProbabilityMeasure μ]
    (a : Ω→ℤ→ℤ) (Y : Finset ℤ) (good : Set Ω) (x : ℤ) (p R : ℝ)
    (hgood : p≤μ.real good) (hconf : ∀ s∈good,a s x∈Y)
    (hR : ∀ y,μ.real {s | ∃ z,a s z=y}=R) :
    p≤(Y.card:ℝ)*R := by
  let E (y : ℤ) := {s | ∃ z,a s z=y}
  have hsub : good⊆⋃ y∈Y,E y := by
    intro s hs
    exact mem_iUnion.mpr ⟨a s x,mem_iUnion.mpr ⟨hconf s hs,x,rfl⟩⟩
  calc
    p≤μ.real good := hgood
    _≤μ.real (⋃ y∈Y,E y) := measureReal_mono hsub (measure_ne_top μ _)
    _≤∑ y∈Y,μ.real (E y) := measureReal_biUnion_finset_le _ _
    _=(Y.card:ℝ)*R := by simp [E,hR]

#print axioms ancestor_survival_lower
end KpzJumpAudit
