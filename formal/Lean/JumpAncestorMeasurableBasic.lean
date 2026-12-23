import JumpPredecessorChains
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic

noncomputable section
open Classical MeasureTheory Set
namespace KpzJumpAudit

variable {Ω : Type*} [MeasurableSpace Ω]

theorem layerValue_measurable (Z : Ω → ℕ → ℝ) (ω : Ω → ℕ → ℕ → ℝ)
    (b d : ℝ) (hZ : ∀ x, Measurable (fun s=>Z s x))
    (hω : ∀ t x, Measurable (fun s=>ω s t x)) :
    ∀ n x, Measurable (fun s=>layerValue (Z s) (ω s) b d n x) := by
  intro n
  induction n with
  | zero => exact hZ
  | succ n ih =>
    intro x
    by_cases hx : x=0
    · subst x
      have he : (fun s=>layerValue (Z s) (ω s) b d (n+1) 0)=
          (fun s=>layerValue (Z s) (ω s) b d n 0+ω s (n+1) 0-b) := by
        funext s
        simp [layerValue]
      rw [he]
      exact ((ih 0).add (hω (n+1) 0)).sub measurable_const
    · have he : (fun s=>layerValue (Z s) (ω s) b d (n+1) x)=
          (fun s=>max (layerValue (Z s) (ω s) b d n x)
            (layerValue (Z s) (ω s) b d n (x-1)-d)+ω s (n+1) x-b) := by
        funext s
        rw [layerValue,if_neg hx]
      rw [he]
      exact (((ih x).max ((ih (x-1)).sub measurable_const)).add (hω (n+1) x)).sub measurable_const

theorem layerParent_measurable (Z : Ω → ℕ → ℝ) (ω : Ω → ℕ → ℕ → ℝ)
    (b d : ℝ) (hZ : ∀ x, Measurable (fun s=>Z s x))
    (hω : ∀ t x, Measurable (fun s=>ω s t x)) (t x : ℕ) :
    Measurable (fun s=>layerParent (Z s) (ω s) b d t x) := by
  let h := layerValue_measurable Z ω b d hZ hω
  unfold layerParent
  by_cases hx : x=0
  · simp [hx]
  · simp only [hx,false_or]
    exact Measurable.ite (measurableSet_lt ((h t (x-1)).sub measurable_const) (h t x))
      measurable_const measurable_const

/-- Selecting a measurable countable index preserves measurability;
this is the step required for recursively tracing actual winners. -/
theorem measurable_countable_select {β : Type*} [MeasurableSpace β]
    (f : ℕ → Ω → β) (h : ∀ i, Measurable (f i))
    (g : Ω → ℕ) (hg : Measurable g) :
    Measurable (fun s=>f (g s) s) := by
  intro A hA
  have he : (fun s=>f (g s) s) ⁻¹' A = ⋃ i : ℕ,(g ⁻¹' {i}) ∩ (f i ⁻¹' A) := by
    ext s
    simp only [mem_preimage,mem_iUnion,mem_inter_iff,mem_singleton_iff]
    constructor
    · intro hs
      exact ⟨g s,rfl,hs⟩
    · rintro ⟨i,hi,hs⟩
      rwa [hi]
  rw [he]
  exact MeasurableSet.iUnion fun i=>(hg (measurableSet_singleton i)).inter (h i hA)

theorem backChain_measurable (P : Ω→ℕ→ℕ→ℕ)
    (hP : ∀ t x,Measurable (fun s=>P s t x)) (n x : ℕ) :
    ∀ k,Measurable (fun s=>backChain (P s) n x k) := by
  intro k
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    exact measurable_countable_select (fun j s=>P s (n-(k+1)) j)
      (hP _) _ ih

theorem winningPosition_measurable (P : Ω→ℕ→ℕ→ℕ)
    (hP : ∀ t x,Measurable (fun s=>P s t x)) (n x t : ℕ) :
    Measurable (fun s=>winningPosition (P s) n x t) :=
  backChain_measurable P hP n x (n-t)

#print axioms layerValue_measurable
#print axioms layerParent_measurable
#print axioms winningPosition_measurable
end KpzJumpAudit
