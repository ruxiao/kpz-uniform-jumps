import Mathlib.MeasureTheory.Measure.MeasuredSets
import Mathlib.MeasureTheory.Constructions.Pi

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal symmDiff
namespace KpzJumpAudit

variable {I A : Type*} [MeasurableSpace A]

/-- Actual finite-coordinate measurable cylinders, allowing arbitrary
joint measurable dependence inside the finite window. -/
def finiteCylinder : Set (Set (I→A)) :=
  {E | MeasurableSet E ∧ ∃ F : Finset I,∀ ω ω' : I→A,
    (∀ i∈F,ω i=ω' i)→(ω∈E↔ω'∈E)}

theorem finiteCylinder_univ : (univ : Set (I→A))∈finiteCylinder := by
  exact ⟨MeasurableSet.univ,∅,by simp⟩

theorem isSetRing_finiteCylinder : IsSetRing (finiteCylinder (I:=I) (A:=A)) := by
  constructor
  · exact ⟨MeasurableSet.empty,∅,by simp⟩
  · intro E F hE hF
    obtain ⟨he,S,hs⟩ := hE
    obtain ⟨hf,T,ht⟩ := hF
    refine ⟨he.union hf,S∪T,?_⟩
    intro ω ω' hw
    rw [Set.mem_union,Set.mem_union,hs ω ω' (fun i hi=>hw i (Finset.mem_union_left _ hi)),
      ht ω ω' (fun i hi=>hw i (Finset.mem_union_right _ hi))]
  · intro E F hE hF
    obtain ⟨he,S,hs⟩ := hE
    obtain ⟨hf,T,ht⟩ := hF
    refine ⟨he.diff hf,S∪T,?_⟩
    intro ω ω' hw
    rw [Set.mem_diff,Set.mem_diff,hs ω ω' (fun i hi=>hw i (Finset.mem_union_left _ hi)),
      ht ω ω' (fun i hi=>hw i (Finset.mem_union_right _ hi))]

theorem finiteCylinder_generate :
    (inferInstance : MeasurableSpace (I→A))=MeasurableSpace.generateFrom (finiteCylinder (I:=I) (A:=A)) := by
  apply le_antisymm
  · change (⨆ i : I,(inferInstance : MeasurableSpace A).comap (fun ω : I→A=>ω i))≤_
    apply iSup_le
    intro i
    intro E hE
    obtain ⟨T,hT,rfl⟩ := hE
    apply MeasurableSpace.measurableSet_generateFrom
    refine ⟨(measurable_pi_apply i) hT,{i},?_⟩
    intro ω ω' hw
    change ω i∈T↔ω' i∈T
    rw [hw i (Finset.mem_singleton_self _)]
  · exact MeasurableSpace.generateFrom_le fun E hE=>hE.1

/-- Finite-window event approximation in probability, not a heuristic
restriction to local functions. Works under every finite product-space
measure (independence is only needed in the next mixing step). -/
theorem finiteCylinder_approx (P : Measure (I→A)) [IsFiniteMeasure P]
    (E : Set (I→A)) (hE : MeasurableSet E) (ε : ℝ≥0∞) (hε : 0<ε) :
    ∃ F∈(finiteCylinder (I:=I) (A:=A)), P (F ∆ E)<ε := by
  apply exists_measure_symmDiff_lt_of_generateFrom_isSetRing
    isSetRing_finiteCylinder _ finiteCylinder_generate hE hε
  refine ⟨{univ},Set.countable_singleton _,?_,by simp⟩
  intro S hs
  have he : S=univ := by simpa using hs
  rw [he]
  exact finiteCylinder_univ

#print axioms finiteCylinder_generate
#print axioms finiteCylinder_approx
end KpzJumpAudit
