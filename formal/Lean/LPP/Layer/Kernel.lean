module

public import LPP.Paths.Rows
public import LPP.LowerTail.Uniqueness
import Mathlib.Tactic.Linarith

/-! # The centered kernel of §7 in lattice coordinates, p. 87 -/

@[expose] public section
noncomputable section
open MeasureTheory

namespace LPP.Layer

variable {a u z w : Site}

/-- Centered passage between communicating sites. The counted layers are
`(layer a, layer z]`, so two consecutive segments have disjoint counted layers. -/
def K (ω : Site → ℝ) (d b : ℝ) (h : a ≤ z) : ℝ :=
  arrival ω h - d * ((z.1:ℝ) - a.1) - b * ((layer z:ℝ) - layer a)

section
variable (ω : Site → ℝ) (d b : ℝ)

theorem K_site {i j s t : ℤ} (h : Communicate s t i j) :
    K ω d b (site_le_site_iff.mpr h) = kernel ω d b h := by
  simp only [K, kernel, layer_site]
  rfl

@[simp] theorem K_self (a : Site) : K ω d b (le_refl a) = 0 := by simp [K]

theorem centeredArrival_le_K (π : Path a z) :
    π.centeredArrival ω d b ≤ K ω d b π.le :=
  sub_le_sub (sub_le_sub (π.arrival_le ω) le_rfl) le_rfl

theorem isGeodesic_iff_centeredArrival (h : a ≤ z) (π : Path a z) :
    π.IsGeodesic ω ↔ π.centeredArrival ω d b = K ω d b h := by
  rw [π.isGeodesic_iff_arrival, Path.centeredArrival, K, sub_left_inj, sub_left_inj]

theorem K_eq_geodesic_score (h : a ≤ z) {π : Path a z} (hπ : π.IsGeodesic ω) :
    K ω d b h = π.centeredArrival ω d b :=
  ((isGeodesic_iff_centeredArrival ω d b h π).mp hπ).symm

theorem K_superadditive (h : a ≤ u) (k : u ≤ z) :
    K ω d b h + K ω d b k ≤ K ω d b (h.trans k) := by
  unfold K
  linarith only [arrival_superadditive ω h k]

theorem K_four_point (ha : Northwest a u) (hz : Northwest w z) (h : a ≤ z) (k : u ≤ w) :
    K ω d b h + K ω d b k ≤
      K ω d b (ha.uncross hz h k).1 + K ω d b (ha.uncross hz h k).2 := by
  unfold K
  linarith only [arrival_four_point ω ha hz h k]

end

theorem K_eq_rowValue (ω : Site → ℝ) (p b : ℝ) (h : a ≤ z) :
    K ω (p-b) b h = rowValue ω p b h - ω a + b := by
  simp only [K, arrival_eq_passage, rowValue, layer, Int.cast_add]
  linarith

@[fun_prop] theorem continuous_K (d b : ℝ) (h : a ≤ z) :
    Continuous (fun ω => K ω d b h) :=
  ((continuous_arrival h).sub continuous_const).sub continuous_const

@[fun_prop] theorem measurable_K (d b : ℝ) (h : a ≤ z) :
    Measurable (fun ω => K ω d b h) :=
  (continuous_K d b h).measurable

theorem measurable_K_of_layers {Ω : Type*} [MeasurableSpace Ω] {W : Ω → Site → ℝ}
    (d b : ℝ) (h : a ≤ z)
    (hw : ∀ v, layer a < layer v → layer v ≤ layer z → Measurable (fun ω => W ω v)) :
    Measurable (fun ω => K (W ω) d b h) :=
  ((measurable_arrival_of_layers h hw).sub measurable_const).sub measurable_const

theorem ae_unique_K {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : ConditionB μ) :
    ∀ᵐ ω ∂iid μ, ∀ (d b : ℝ) (a z : Site) (h : a ≤ z),
      ∃! π : Path a z, π.centeredArrival ω d b = K ω d b h := by
  filter_upwards [LowerTail.ae_unique_geodesic hμ] with ω hω
  intro d b a z h
  simpa only [← isGeodesic_iff_centeredArrival ω d b h] using hω a z h

end LPP.Layer
