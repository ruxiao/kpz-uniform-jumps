module

public import LPP.Disjoint.Split
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith

/-!
# The product comparison in Lemma 3.4

Split one site at a time by integrating the two-order inequality under a
measure-preserving swap. Only the second factor of each term needs a finite
support. Passing to countably many terms uses continuity from below.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology

namespace LPP.Disjoint

private theorem indicator_pair_le {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] {e : Ω → Ω} (he : MeasurePreserving e ν ν)
    {A B : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (h : ∀ z, bit (z ∈ A) + bit (e z ∈ A) ≤ bit (z ∈ B) + bit (e z ∈ B)) :
    ν.real A ≤ ν.real B := by
  let f (S : Set Ω) := S.indicator (fun _ => (1 : ℝ))
  have hi (S : Set Ω) (hs : MeasurableSet S) : Integrable (f S) ν :=
    (integrable_const _).indicator hs
  have hx (S : Set Ω) (hs : MeasurableSet S) : Integrable (fun x => f S (e x)) ν :=
    he.integrable_comp_of_integrable (hi S hs)
  have hsum (S : Set Ω) (hs : MeasurableSet S) :
      (∫ z, f S z + f S (e z) ∂ν) = ν.real S + ν.real S := by
    have ht := integral_map (μ := ν) (f := f S) he.measurable.aemeasurable
      (by rw [he.map_eq]; exact (hi S hs).aestronglyMeasurable)
    rw [he.map_eq] at ht
    rw [integral_add (hi S hs) (hx S hs), ← ht]
    simp only [f, integral_indicator_const _ hs, smul_eq_mul, mul_one]
  have hh : (∫ z, f A z + f A (e z) ∂ν) ≤ ∫ z, f B z + f B (e z) ∂ν := by
    refine integral_mono ((hi A hA).add (hx A hA)) ((hi B hB).add (hx B hB)) ?_
    intro z
    simpa only [Pi.add_apply, f, Set.indicator, bit] using h z
  rw [hsum A hA, hsum B hB] at hh
  linarith

variable {ι α κ : Type*} [DecidableEq ι] [MeasurableSpace α] [Countable κ]

theorem measurable_mix (S : Finset ι) : Measurable (mix (α := α) S) := by
  refine measurable_pi_iff.mpr fun j => ?_
  by_cases h : j ∈ S
  · simp only [mix, ite_eq_left h]
    exact (measurable_pi_apply j).comp measurable_snd
  · simp only [mix, ite_eq_right h]
    exact (measurable_pi_apply j).comp measurable_fst

variable {E F : κ → Set (ι → α)}

theorem measurableSet_splitEvent (hme : ∀ k, MeasurableSet (E k))
    (hmf : ∀ k, MeasurableSet (F k)) (S : Finset ι) :
    MeasurableSet (splitEvent E F S) := by
  simp only [splitEvent, Occurs, ofPred_exists]
  exact MeasurableSet.iUnion fun k =>
    ((hme k).preimage measurable_fst).inter ((hmf k).preimage (measurable_mix S))

variable [LinearOrder α] (μ : ι → Measure α) [∀ i, IsProbabilityMeasure (μ i)]

theorem split_mono (he : ∀ k, IsUpperSet (E k)) (hf : ∀ k, IsUpperSet (F k))
    (hme : ∀ k, MeasurableSet (E k)) (hmf : ∀ k, MeasurableSet (F k))
    (h : ∀ k i, Ignores (E k) i ∨ Ignores (F k) i) (S : Finset ι) :
    (Measure.infinitePi μ).real {x | ∃ k, x ∈ E k ∧ x ∈ F k} ≤
      ((Measure.infinitePi μ).prod (Measure.infinitePi μ)).real (splitEvent E F S) := by
  induction S using Finset.induction_on with
  | empty =>
    have ha : MeasurableSet {x | ∃ k, x ∈ E k ∧ x ∈ F k} := by
      rw [ofPred_exists]
      exact MeasurableSet.iUnion fun k => (hme k).inter (hmf k)
    have eq : splitEvent E F ∅ = Prod.fst ⁻¹' {x | ∃ k, x ∈ E k ∧ x ∈ F k} := by
      ext z
      have hm : mix ∅ z = z.1 := by funext j; simp [mix]
      simp [splitEvent, Occurs, hm]
    rw [eq, ← map_measureReal_apply measurable_fst ha, measurePreserving_fst.map_eq]
  | @insert i S hi ih =>
    exact ih.trans (indicator_pair_le (swapAt_preserving μ i)
      (measurableSet_splitEvent hme hmf S) (measurableSet_splitEvent hme hmf _)
      (split_bits he hf (fun k => h k i) hi))

/-- Countable paired-event comparison (3.14). A site can be shared across
different terms, but within each term at least one event ignores that site. -/
theorem term_union_le (he : ∀ k, IsUpperSet (E k)) (hf : ∀ k, IsUpperSet (F k))
    (hme : ∀ k, MeasurableSet (E k)) (hmf : ∀ k, MeasurableSet (F k))
    (h : ∀ k i, Ignores (E k) i ∨ Ignores (F k) i)
    (hs : ∀ k, ∃ S : Finset ι, ∀ x ∈ F k, ∀ y, (∀ i ∈ S, y i = x i) → y ∈ F k) :
    (Measure.infinitePi μ).real {x | ∃ k, x ∈ E k ∧ x ∈ F k} ≤
      ((Measure.infinitePi μ).prod (Measure.infinitePi μ)).real
        {z | ∃ k, z.1 ∈ E k ∧ z.2 ∈ F k} := by
  classical
  choose T hT using hs
  let A (t : Finset κ) := {x | ∃ k : t, x ∈ E k ∧ x ∈ F k}
  have hm : Monotone A := by
    rintro t u htu x ⟨⟨k,hk⟩,ha,hb⟩
    exact ⟨⟨k,htu hk⟩,ha,hb⟩
  have hu : ⋃ t, A t = {x | ∃ k, x ∈ E k ∧ x ∈ F k} := by
    ext x
    rw [mem_iUnion]
    constructor
    · rintro ⟨t,k,ha,hb⟩
      exact ⟨k,ha,hb⟩
    · rintro ⟨k,ha,hb⟩
      exact ⟨{k},⟨k,by simp⟩,ha,hb⟩
  rw [← hu]
  have ht : Tendsto (fun t => (Measure.infinitePi μ).real (A t)) atTop
      (𝓝 ((Measure.infinitePi μ).real (⋃ t, A t))) :=
    (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
      (tendsto_measure_iUnion_atTop (μ := Measure.infinitePi μ) hm)
  refine le_of_tendsto ht (Eventually.of_forall fun t => ?_)
  refine (split_mono μ (E := fun k : t => E k) (F := fun k : t => F k)
    (fun k => he k) (fun k => hf k) (fun k => hme k) (fun k => hmf k)
    (fun k => h k) (t.biUnion T)).trans (measureReal_mono ?_)
  rintro z ⟨k,ha,hb⟩
  refine ⟨k,ha,hT k _ hb z.2 ?_⟩
  intro i hi
  have hi' : i ∈ t.biUnion T := Finset.mem_biUnion.mpr ⟨k,k.property,hi⟩
  simp [mix,hi']

end LPP.Disjoint
