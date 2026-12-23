import JumpAncestorIntegerShift
import JumpAncestorMeasurableBasic

noncomputable section
open Classical MeasureTheory Set
namespace KpzJumpAudit

variable {Ω : Type*} [MeasurableSpace Ω]

theorem intValue_measurable (Z : Ω→ℤ→ℝ) (ω : Ω→ℕ→ℤ→ℝ) (b d : ℝ)
    (hZ : ∀ x,Measurable (fun s=>Z s x)) (hω : ∀ t x,Measurable (fun s=>ω s t x)) :
    ∀ n x, Measurable (fun s=>intValue (Z s) (ω s) b d n x) := by
  intro n
  induction n with
  | zero => exact hZ
  | succ n ih =>
    intro x
    exact (((ih x).max ((ih (x-1)).sub measurable_const)).add (hω (n+1) x)).sub measurable_const

theorem intParent_measurable (Z : Ω→ℤ→ℝ) (ω : Ω→ℕ→ℤ→ℝ) (b d : ℝ)
    (hZ : ∀ x,Measurable (fun s=>Z s x)) (hω : ∀ t x,Measurable (fun s=>ω s t x)) (n x) :
    Measurable (fun s=>intParent (Z s) (ω s) b d n x) := by
  let h := intValue_measurable Z ω b d hZ hω
  exact Measurable.ite (measurableSet_lt ((h n (x-1)).sub measurable_const) (h n x))
    measurable_const measurable_const

theorem measurable_int_select {β : Type*} [MeasurableSpace β]
    (f : ℤ→Ω→β) (h : ∀ i,Measurable (f i))
    (g : Ω→ℤ) (hg : Measurable g) : Measurable (fun s=>f (g s) s) := by
  intro A hA
  have he : (fun s=>f (g s) s) ⁻¹' A = ⋃ i : ℤ,(g ⁻¹' {i}) ∩ (f i ⁻¹' A) := by
    ext s
    simp only [mem_preimage,mem_iUnion,mem_inter_iff,mem_singleton_iff]
    constructor
    · intro hs;exact ⟨g s,rfl,hs⟩
    · rintro ⟨i,hi,hs⟩;rwa [hi]
  rw [he]
  exact MeasurableSet.iUnion fun i=>(hg (measurableSet_singleton i)).inter (h i hA)

theorem intAncestor_measurable (Z : Ω→ℤ→ℝ) (ω : Ω→ℕ→ℤ→ℝ) (b d : ℝ)
    (hZ : ∀ x,Measurable (fun s=>Z s x)) (hω : ∀ t x,Measurable (fun s=>ω s t x)) :
    ∀ n x,Measurable (fun s=>intAncestor (Z s) (ω s) b d n x) := by
  intro n
  induction n with
  | zero => intro x;exact measurable_const
  | succ n ih =>
    intro x
    exact measurable_int_select (fun j s=>intAncestor (Z s) (ω s) b d n j) ih _
      (intParent_measurable Z ω b d hZ hω n x)

#print axioms intAncestor_measurable
end KpzJumpAudit
