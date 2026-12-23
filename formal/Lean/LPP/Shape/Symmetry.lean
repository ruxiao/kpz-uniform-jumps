module

public import LPP.Shape.Prices

/-! # Interchange of the two axes, pp. 30 and 171 -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology

namespace LPP

variable {x y : Site}

def transposeWeights (ω : Site → ℝ) (x : Site) := ω x.swap

theorem iid_transpose (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    MeasurePreserving transposeWeights (iid μ) (iid μ) := by
  let e : Site ≃ Site := Equiv.prodComm ℤ ℤ
  have he : transposeWeights = ⇑(MeasurableEquiv.piCongrLeft (fun _ : Site => ℝ) e) := by
    funext ω x
    obtain ⟨y, rfl⟩ := e.surjective x
    rw [MeasurableEquiv.piCongrLeft_apply_apply]
    rfl
  refine ⟨by unfold transposeWeights; fun_prop, ?_⟩
  rw [he]
  exact Measure.infinitePi_map_piCongrLeft (fun _ : Site => μ) e

theorem Step.swap (h : Step x y) : Step x.swap y.swap := by
  rcases h with rfl | rfl
  · exact Or.inr rfl
  · exact Or.inl rfl

def Path.swap : {x y : Site} → Path x y → Path x.swap y.swap
  | _, _, .nil _ => .nil _
  | _, _, .cons h q => .cons h.swap q.swap

theorem Path.departure_swap (p : Path x y) (ω : Site → ℝ) :
    p.swap.departure ω = p.departure (transposeWeights ω) := by
  induction p with
  | nil => rfl
  | cons h p ih => simp only [swap, departure_cons, ih, transposeWeights]

private theorem passage_transpose_le (ω : Site → ℝ) (h : x ≤ y) :
    passage (transposeWeights ω) h ≤
      passage ω (show x.swap ≤ y.swap from ⟨h.2, h.1⟩) := by
  obtain ⟨p, hp⟩ := exists_geodesic (transposeWeights ω) h
  rw [← hp, ← p.departure_swap]
  exact p.swap.departure_le ω

theorem passage_transpose (ω : Site → ℝ) (h : x ≤ y) :
    passage (transposeWeights ω) h =
      passage ω (show x.swap ≤ y.swap from ⟨h.2, h.1⟩) :=
  le_antisymm (passage_transpose_le ω h)
    (passage_transpose_le (transposeWeights ω) (show x.swap ≤ y.swap from ⟨h.2,h.1⟩))

namespace Shape

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

theorem meanPassage_transpose (μ : Measure ℝ) [IsProbabilityMeasure μ] (h : x ≤ y) :
    meanPassage μ h = meanPassage μ (show x.swap ≤ y.swap from ⟨h.2,h.1⟩) := by
  have hi := integral_map_of_stronglyMeasurable (iid_transpose μ).measurable
    (μ := iid μ) (measurable_passage h).stronglyMeasurable
  rw [(iid_transpose μ).map_eq] at hi
  simp_rw [passage_transpose] at hi
  exact hi

theorem shape_transpose (hμ : ConditionB μ) (h : 0 ≤ x) :
    g μ h = g μ (show 0 ≤ x.swap from ⟨h.2, h.1⟩) := by
  apply tendsto_nhds_unique (expected_tendsto hμ h)
  apply (expected_tendsto hμ (show 0 ≤ x.swap from ⟨h.2,h.1⟩)).congr
  intro n
  exact congrArg (fun t : ℝ => t / n) (meanPassage_transpose μ (nsmul_nonneg h n)).symm

theorem realShape_transpose (hμ : ConditionB μ) {z : ℝ × ℝ} (hz : 0 ≤ z) :
    realShape μ z = realShape μ z.swap := by
  apply tendsto_nhds_unique (realShape_tendsto hμ hz)
  apply (realShape_tendsto hμ (show 0 ≤ z.swap from ⟨hz.2, hz.1⟩)).congr
  intro n
  exact congrArg (fun t : ℝ => t / n)
    (shape_transpose hμ (latticeFloor_nonneg ((n : ℝ) • z))).symm

theorem simplex_symmetric (hμ : ConditionB μ) (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
    simplex μ (1 - u) = simplex μ u := by
  unfold simplex
  rw [sub_sub_cancel]
  exact (realShape_transpose hμ (z := (u,1-u)) ⟨hu.1,sub_nonneg.mpr hu.2⟩).symm

end Shape
end LPP
