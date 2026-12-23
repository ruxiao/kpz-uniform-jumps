module

public import LPP.Shape.Rays
public import LPP.Paths.Influence
import Mathlib.Probability.Independence.InfinitePi

/-!
# The finite product of independent layers

For a passage of length `n`, take `n` independent copies of the full environment
and use one copy on each departure layer. The selected coordinates have the
original product law. Clipping each selected value to `[0, 1]` preserves that law
under (B) and gives pointwise bounds even outside the full-measure event.
This reduces the concentration estimate of §3.1, p. 30, to bounded differences
on a finite product.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace LPP.Shape

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {n : ℕ} {x y : Site}

/-- The site picks its own coordinate from the indicated copy of the environment. -/
def selectCopy (index : Site → Fin n) (v : Fin n → Site → ℝ) : Site → ℝ :=
  fun z => v (index z) z

/-- Even if several sites use the same copy, their pairs of indices are distinct. -/
theorem selectCopy_preserving (μ : Measure ℝ) [IsProbabilityMeasure μ] (index : Site → Fin n) :
    MeasurePreserving (selectCopy index) (Measure.pi (fun _ : Fin n => iid μ)) (iid μ) := by
  let pick (z : Site) : Fin n × Site := (index z, z)
  have hinj : Function.Injective pick := fun _ _ he => congrArg Prod.snd he
  let Q := Measure.infinitePi (fun _ : Fin n × Site => μ)
  have hflat : MeasurePreserving (MeasurableEquiv.curry (Fin n) Site ℝ).symm
      (Measure.pi (fun _ : Fin n => iid μ)) Q := by
    refine ⟨(MeasurableEquiv.curry (Fin n) Site ℝ).symm.measurable, ?_⟩
    rw [← Measure.infinitePi_eq_pi]
    exact Measure.infinitePi_map_curry_symm (fun (_ : Fin n) (_ : Site) => μ)
  have hsel : MeasurePreserving (fun ω : Fin n × Site → ℝ => fun z => ω (pick z)) Q (iid μ) :=
    ⟨by fun_prop, Measure.map_infinitePi_infinitePi_of_inj
      (Ω := fun _ : Fin n × Site => ℝ) (P := fun _ => μ) hinj⟩
  exact hsel.comp hflat

def clip (ω : Site → ℝ) : Site → ℝ := fun z => max 0 (min 1 (ω z))

theorem clip_mem (ω : Site → ℝ) (z : Site) : clip ω z ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem clip_preserving (hμ : ConditionB μ) : MeasurePreserving clip (iid μ) (iid μ) := by
  refine (MeasurePreserving.id (iid μ)).congr (by unfold clip; fun_prop) ?_
  filter_upwards [hμ.ae_weights] with ω hω
  funext z
  simp [clip, min_eq_right (hω z).2, max_eq_right (hω z).1]

/-- Outside the layers counted by the passage the choice of copy is arbitrary. -/
def layerIndex (h : layer x < layer y) (z : Site) : Fin (layer y - layer x).toNat :=
  if hz : (layer z - layer x).toNat < (layer y - layer x).toNat then
    ⟨(layer z - layer x).toNat, hz⟩ else ⟨0, by omega⟩

theorem layerIndex_spec (h : layer x < layer y) {z : Site} (hl : x ≤ z) (hu : z < y) :
    layer z = layer x + ((layerIndex h z).val : ℤ) := by
  have hm := layer_mono hl
  have hz : layer z < layer y := by
    rw [lt_iff_le_not_ge, Prod.le_def, Prod.le_def] at hu
    unfold layer
    omega
  unfold layerIndex
  split <;> simp only <;> omega

def layerField (h : layer x < layer y) :
    (Fin (layer y - layer x).toNat → Site → ℝ) → Site → ℝ :=
  clip ∘ selectCopy (layerIndex h)

theorem layerField_preserving (hμ : ConditionB μ) (h : layer x < layer y) :
    MeasurePreserving (layerField h)
      (Measure.pi (fun _ : Fin (layer y - layer x).toNat => iid μ)) (iid μ) :=
  (clip_preserving hμ).comp (selectCopy_preserving μ (layerIndex h))

/-- One copy affects at most one of the departure layers. -/
theorem layerField_bounded_difference (hxy : x ≤ y) (h : layer x < layer y)
    (i : Fin (layer y - layer x).toNat) (v w : Fin (layer y - layer x).toNat → Site → ℝ)
    (heq : ∀ j, j ≠ i → v j = w j) :
    |passage (layerField h v) hxy - passage (layerField h w) hxy| ≤ 1 := by
  let k := layer x + (i.val : ℤ)
  refine (abs_passage_sub_le_sum hxy (fun l => if l = k then 1 else 0) ?_).trans ?_
  · intro z hl hu
    by_cases hz : layer z = k
    · simp only [hz]
      have hv : layerField h v z ∈ Set.Icc (0 : ℝ) 1 := clip_mem _ z
      have hw : layerField h w z ∈ Set.Icc (0 : ℝ) 1 := clip_mem _ z
      exact abs_sub_le_iff.mpr
        ⟨(sub_le_self _ hw.1).trans hv.2, (sub_le_self _ hv.1).trans hw.2⟩
    · have hne : layerIndex h z ≠ i := by
        intro he
        apply hz
        rw [layerIndex_spec h hl hu, he]
      simp [layerField, clip, selectCopy, heq _ hne, hz]
  · rw [Finset.sum_ite_eq']
    split <;> simp

/-- The unit bounded-differences theorem on a finite product. -/
abbrev FiniteProductBound : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    {n : ℕ} (_hn : 0 < n) (F : (Fin n → Ω) → ℝ) (_hm : Measurable F)
    (C : ℝ) (_hb : ∀ v, |F v| ≤ C)
    (_hlip : ∀ (i : Fin n) (v w : Fin n → Ω),
      (∀ j, j ≠ i → v j = w j) → |F v - F w| ≤ 1)
    (t : ℝ) (_ht : 0 < t),
    let P := Measure.pi (fun _ : Fin n => ν)
    P {v | t < |F v - ∫ u, F u ∂P|} ≤ ENNReal.ofReal (2 * Real.exp (-2 * t ^ 2 / (n : ℝ)))

/-- Conditional only on the finite product theorem. The passage-specific part,
including preservation of the law and the bound for every sample, is proved above. -/
theorem concentration_of_bounded_differences (hμ : ConditionB μ) (hbd : FiniteProductBound) :
    Concentration μ := by
  intro x y hxy h t ht
  let n := (layer y - layer x).toNat
  have hn : 0 < n := by unfold n; omega
  let P := Measure.pi (fun _ : Fin n => iid μ)
  let F (v : Fin n → Site → ℝ) := passage (layerField h v) hxy
  have hp : MeasurePreserving (layerField h) P (iid μ) := layerField_preserving hμ h
  have hm : Measurable F := (measurable_passage hxy).comp hp.measurable
  have hb (v : Fin n → Site → ℝ) : |F v| ≤ ((layer y - layer x : ℤ) : ℝ) := by
    have hw : ∀ z, layerField h v z ∈ Set.Icc (0 : ℝ) 1 := clip_mem _
    have he := passage_mem_Icc hw hxy
    exact (abs_of_nonneg he.1).le.trans he.2
  have hmean : meanPassage μ hxy = ∫ v, F v ∂P := by
    have hm' := integral_map_of_stronglyMeasurable hp.measurable
      (μ := P) (measurable_passage hxy).stronglyMeasurable
    rw [hp.map_eq] at hm'
    exact hm'
  have hevent : MeasurableSet {ω | t < |passage ω hxy - meanPassage μ hxy|} :=
    measurableSet_lt measurable_const ((continuous_passage hxy).sub continuous_const).abs.measurable
  have hn' : (n : ℝ) = ((layer y - layer x : ℤ) : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (sub_nonneg.mpr h.le)]
  rw [← hp.measure_preimage hevent.nullMeasurableSet, ← hn']
  change P {v | t < |F v - meanPassage μ hxy|} ≤ _
  rw [hmean]
  exact hbd (iid μ) hn F hm _ hb (layerField_bounded_difference hxy h) t ht

end LPP.Shape
