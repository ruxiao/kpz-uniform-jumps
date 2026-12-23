import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set

noncomputable section
open MeasureTheory Set
namespace KpzJumpAudit

/-- A state-dependent choice among measure-preserving maps is itself
measure-preserving if each map preserves the choice on its own fiber.
The proof is by a finite disjoint partition, not by assuming that
conditioning on the chosen index preserves the whole product law. -/
theorem predictable_permutation {Ω I : Type*} [MeasurableSpace Ω]
    [Fintype I] [DecidableEq I] [MeasurableSpace I] [MeasurableSingletonClass I]
    (P : Measure Ω) (choose : Ω → I) (hchoose : Measurable choose)
    (f : I → Ω → Ω) (hf : ∀ i,MeasurePreserving (f i) P P)
    (hinv : ∀ i ω,choose (f i ω)=i ↔ choose ω=i) :
    MeasurePreserving (fun ω => f (choose ω) ω) P P := by
  classical
  let F := fun ω => f (choose ω) ω
  let C (i : I) := {ω | choose ω=i}
  have hC (i : I) : MeasurableSet (C i) :=
    hchoose (measurableSet_singleton i)
  have hpre (E : Set Ω) : F ⁻¹' E = ⋃ i : I, C i ∩ (f i) ⁻¹' E := by
    ext ω
    simp only [mem_preimage,mem_iUnion,mem_inter_iff,C,mem_setOf_eq,F]
    constructor
    · intro H
      exact ⟨choose ω,rfl,H⟩
    · rintro ⟨i,hi,H⟩
      rw [hi]
      exact H
  have hF : Measurable F := by
    intro E hE
    rw [hpre E]
    exact MeasurableSet.iUnion fun i => (hC i).inter ((hf i).measurable hE)
  refine ⟨hF,Measure.ext fun E hE => ?_⟩
  rw [Measure.map_apply hF hE,hpre E]
  have hdis : Pairwise (Function.onFun Disjoint (fun i : I => C i ∩ (f i) ⁻¹' E)) := by
    intro i j hij
    change Disjoint (C i ∩ (f i) ⁻¹' E) (C j ∩ (f j) ⁻¹' E)
    rw [Set.disjoint_left]
    intro ω hi hj
    exact hij (hi.1.symm.trans hj.1)
  have hm (i : I) : MeasurableSet (C i ∩ (f i) ⁻¹' E) :=
    (hC i).inter ((hf i).measurable hE)
  rw [measure_iUnion hdis hm]
  have heq (i : I) : C i ∩ (f i) ⁻¹' E=(f i) ⁻¹' (C i∩E) := by
    ext ω
    simp only [mem_inter_iff,mem_preimage,C,mem_setOf_eq,hinv]
  simp_rw [heq, (fun i => (hf i).measure_preimage ((hC i).inter hE).nullMeasurableSet)]
  have hdis' : Pairwise (Function.onFun Disjoint (fun i : I => C i ∩ E)) := by
    intro i j hij
    change Disjoint (C i ∩ E) (C j ∩ E)
    rw [Set.disjoint_left]
    intro ω hi hj
    exact hij (hi.1.symm.trans hj.1)
  rw [←measure_iUnion hdis' (fun i => (hC i).inter hE)]
  congr 1
  ext ω
  simp only [mem_iUnion,mem_inter_iff,C,mem_setOf_eq]
  exact ⟨fun ⟨_,_,H⟩=> H,fun H=>⟨choose ω,rfl,H⟩⟩

/-- The adaptive transposition of two slots of an iid product. Selector
invariance is a precise measurable-predictability condition. -/
theorem predictable_swap {I A : Type*} [Fintype I] [DecidableEq I]
    [MeasurableSpace I] [MeasurableSingletonClass I] [MeasurableSpace A]
    (μ : Measure A) [IsProbabilityMeasure μ] (k : I)
    (j : (I → A) → I) (hj : Measurable j)
    (hfix : ∀ i ω,j (fun a => ω (Equiv.swap k i a))=i ↔ j ω=i) :
    MeasurePreserving (fun ω a => ω (Equiv.swap k (j ω) a))
      (Measure.pi fun _ : I => μ) (Measure.pi fun _ : I => μ) := by
  apply predictable_permutation _ j hj (fun i ω a => ω (Equiv.swap k i a)) _ hfix
  intro i
  convert measurePreserving_piCongrLeft (fun _ : I => μ) (Equiv.swap k i) using 1
  funext ω a
  conv_rhs => rw [← Equiv.apply_symm_apply (Equiv.swap k i) a, MeasurableEquiv.piCongrLeft_apply_apply]
  rw [Equiv.symm_swap]

#print axioms predictable_permutation
#print axioms predictable_swap
end KpzJumpAudit
