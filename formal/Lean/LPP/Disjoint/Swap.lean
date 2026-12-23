module

public import Mathlib.Probability.Independence.InfinitePi

/-!
# Exchange one coordinate between two independent samples, pp. 42–43

View the two samples as one product indexed by Bool × ι. The exchange
is a permutation of this index set preserving the law of each coordinate.
No countability assumption on the sites or order on the values is needed.
-/

@[expose] public section
open MeasureTheory

namespace LPP.Disjoint

variable {ι α : Type*} [DecidableEq ι]

def swapAt (i : ι) (z : (ι → α) × (ι → α)) : (ι → α) × (ι → α) :=
  (Function.update z.1 i (z.2 i), Function.update z.2 i (z.1 i))

@[simp] theorem swapAt_fst (i : ι) (z : (ι → α) × (ι → α)) :
    (swapAt i z).1 i = z.2 i := Function.update_self ..

@[simp] theorem swapAt_snd (i : ι) (z : (ι → α) × (ι → α)) :
    (swapAt i z).2 i = z.1 i := Function.update_self ..

theorem swapAt_fst_of_ne {i j : ι} (h : j ≠ i) (z : (ι → α) × (ι → α)) :
    (swapAt i z).1 j = z.1 j := Function.update_of_ne h _ _

theorem swapAt_snd_of_ne {i j : ι} (h : j ≠ i) (z : (ι → α) × (ι → α)) :
    (swapAt i z).2 j = z.2 j := Function.update_of_ne h _ _

@[simp] theorem swapAt_swapAt (i : ι) (z : (ι → α) × (ι → α)) :
    swapAt i (swapAt i z) = z := by
  ext j <;> by_cases h : j = i <;> simp [swapAt, h]

variable [MeasurableSpace α]

@[fun_prop] theorem measurable_swapAt (i : ι) :
    Measurable (swapAt (α := α) i) := by
  unfold swapAt
  fun_prop

private def samples (f : Bool × ι → α) : (ι → α) × (ι → α) :=
  (fun j ↦ f (false, j), fun j ↦ f (true, j))

omit [DecidableEq ι] in
private theorem measurable_samples :
    Measurable (samples (ι := ι) (α := α)) := by
  unfold samples
  fun_prop

omit [MeasurableSpace α] in
private theorem samples_exchange (i : ι) :
    swapAt (α := α) i ∘ samples =
      samples ∘ (fun f : Bool × ι → α ↦ f ∘ Equiv.swap (false, i) (true, i)) := by
  funext f
  ext j
  · by_cases h : j = i
    · subst j
      simp [samples]
    · rw [Function.comp_apply, swapAt_fst_of_ne h]
      simp [samples, Equiv.swap_apply_of_ne_of_ne, h]
  · by_cases h : j = i
    · subst j
      simp [samples]
    · rw [Function.comp_apply, swapAt_snd_of_ne h]
      simp [samples, Equiv.swap_apply_of_ne_of_ne, h]

variable (μ : ι → Measure α) [∀ j, IsProbabilityMeasure (μ j)]

omit [DecidableEq ι] in
private theorem map_samples :
    (Measure.infinitePi (fun s : Bool × ι ↦ μ s.2)).map samples =
      (Measure.infinitePi μ).prod (Measure.infinitePi μ) := by
  have he := Measure.infinitePi_map_eval_prod (P := fun _ : Bool ↦ Measure.infinitePi μ)
    (show false ≠ true by decide)
  rw [← Measure.infinitePi_map_curry (fun _ : Bool ↦ μ),
    Measure.map_map (by fun_prop) (by fun_prop)] at he
  exact he

/-- The joint product law is unchanged by exchanging the two values at i.
The coordinate laws may differ from site to site. -/
theorem swapAt_preserving (i : ι) :
    MeasurePreserving (swapAt i)
      ((Measure.infinitePi μ).prod (Measure.infinitePi μ))
      ((Measure.infinitePi μ).prod (Measure.infinitePi μ)) := by
  let e := Equiv.swap (false, i) (true, i)
  have he : (fun s : Bool × ι ↦ μ (e s).2) = (fun s ↦ μ s.2) := by
    funext s
    by_cases h : s = (false, i)
    · subst s
      simp [e]
    by_cases h' : s = (true, i)
    · subst s
      simp [e]
    rw [show e s = s from Equiv.swap_apply_of_ne_of_ne h h']
  have hs := Measure.map_infinitePi_infinitePi_of_inj (P := fun s : Bool × ι ↦ μ s.2)
    e.injective
  rw [he] at hs
  refine ⟨measurable_swapAt i, ?_⟩
  rw [← map_samples μ, Measure.map_map (measurable_swapAt i) measurable_samples,
    samples_exchange i, ← Measure.map_map measurable_samples (by fun_prop)]
  exact congrArg (fun ν ↦ ν.map (samples (ι := ι) (α := α))) hs

end LPP.Disjoint

