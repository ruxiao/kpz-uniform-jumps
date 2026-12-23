module

public import LPP.Paths.Crossing
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Topology.Order.Lattice

/-!
# Measurability of last-passage values

The maxima are continuous on the space of real weight fields with the product
topology. In an arbitrary measurable space, measurability of just the coordinates
on the counted layers suffices. The half-open intervals differ for the two scores.
-/

public section

namespace LPP

variable {x y v : Site} {s t i j : ℤ}

@[fun_prop] theorem Path.continuous_departure (p : Path x y) :
    Continuous (fun ω : Site → ℝ => p.departure ω) := by
  induction p with
  | nil => exact continuous_const
  | cons e p ih =>
    simp only [Path.departure_cons]
    exact (continuous_apply _).add ih

@[fun_prop] theorem Path.continuous_arrival (p : Path x y) :
    Continuous (fun ω : Site → ℝ => p.arrival ω) := by
  simp only [Path.arrival_eq_departure]
  exact (p.continuous_departure.add (continuous_apply y)).sub (continuous_apply x)

@[fun_prop] theorem continuous_passage (h : x ≤ y) :
    Continuous (fun ω : Site → ℝ => passage ω h) := by
  have := Path.nonempty_iff.mpr h
  let := Fintype.ofFinite (Path x y)
  simp only [passage, ← Finset.sup'_univ_eq_ciSup]
  exact Continuous.finset_sup'_apply _ (f := fun p : Path x y => fun ω => p.departure ω)
    (fun p _ => p.continuous_departure)

@[fun_prop] theorem continuous_arrival (h : x ≤ y) :
    Continuous (fun ω : Site → ℝ => arrival ω h) := by
  simp only [arrival_eq_passage]
  exact ((continuous_passage h).add (continuous_apply y)).sub (continuous_apply x)

@[fun_prop] theorem continuous_kernel (d b : ℝ) (h : Communicate s t i j) :
    Continuous (fun ω : Site → ℝ => kernel ω d b h) :=
  ((continuous_arrival _).sub continuous_const).sub continuous_const

@[fun_prop] theorem Path.measurable_departure (p : Path x y) :
    Measurable (fun ω : Site → ℝ => p.departure ω) :=
  p.continuous_departure.measurable

@[fun_prop] theorem Path.measurable_arrival (p : Path x y) :
    Measurable (fun ω : Site → ℝ => p.arrival ω) :=
  p.continuous_arrival.measurable

@[fun_prop] theorem measurable_passage (h : x ≤ y) :
    Measurable (fun ω : Site → ℝ => passage ω h) :=
  (continuous_passage h).measurable

@[fun_prop] theorem measurable_arrival (h : x ≤ y) :
    Measurable (fun ω : Site → ℝ => arrival ω h) :=
  (continuous_arrival h).measurable

@[fun_prop] theorem measurable_kernel (d b : ℝ) (h : Communicate s t i j) :
    Measurable (fun ω : Site → ℝ => kernel ω d b h) :=
  (continuous_kernel d b h).measurable

theorem measurableSet_isGeodesic (p : Path x y) :
    MeasurableSet {ω : Site → ℝ | p.IsGeodesic ω} :=
  measurableSet_eq_fun p.measurable_departure (measurable_passage p.le)

theorem measurableSet_exists_geodesic_visits (h : x ≤ v) (k : v ≤ y) :
    MeasurableSet {ω : Site → ℝ | ∃ p : Path x y, p.IsGeodesic ω ∧ p.Visits v} := by
  simp only [← passage_eq_iff_exists_geodesic_visits _ h k]
  exact measurableSet_eq_fun ((continuous_passage h).add (continuous_passage k)).measurable
    (measurable_passage (h.trans k))

section Layers

variable {Ω : Type*} [MeasurableSpace Ω] {W : Ω → Site → ℝ}

theorem Path.measurable_departure_of_layers (p : Path x y)
    (h : ∀ v, layer x ≤ layer v → layer v < layer y → Measurable (fun ω => W ω v)) :
    Measurable (fun ω => p.departure (W ω)) := by
  induction p with
  | nil => exact measurable_const
  | @cons x z y e p ih =>
    have he := e.layer_eq
    have hm := layer_mono p.le
    simp only [Path.departure_cons]
    exact (h x le_rfl (by omega)).add (ih (fun v hl hu => h v (by omega) hu))

theorem Path.measurable_arrival_of_layers (p : Path x y)
    (h : ∀ v, layer x < layer v → layer v ≤ layer y → Measurable (fun ω => W ω v)) :
    Measurable (fun ω => p.arrival (W ω)) := by
  induction p with
  | nil => exact measurable_const
  | @cons x z y e p ih =>
    have he := e.layer_eq
    simp only [Path.arrival_cons]
    exact (h z (by omega) (layer_mono p.le)).add (ih (fun v hl hu => h v (by omega) hu))

theorem measurable_passage_of_layers (h : x ≤ y)
    (hw : ∀ v, layer x ≤ layer v → layer v < layer y → Measurable (fun ω => W ω v)) :
    Measurable (fun ω => passage (W ω) h) :=
  Measurable.iSup (f := fun p : Path x y => fun ω => p.departure (W ω))
    (fun p => p.measurable_departure_of_layers hw)

theorem measurable_arrival_of_layers (h : x ≤ y)
    (hw : ∀ v, layer x < layer v → layer v ≤ layer y → Measurable (fun ω => W ω v)) :
    Measurable (fun ω => arrival (W ω) h) :=
  Measurable.iSup (f := fun p : Path x y => fun ω => p.arrival (W ω))
    (fun p => p.measurable_arrival_of_layers hw)

theorem measurable_kernel_of_layers (d b : ℝ) (h : Communicate s t i j)
    (hw : ∀ v, s < layer v → layer v ≤ t → Measurable (fun ω => W ω v)) :
    Measurable (fun ω => kernel (W ω) d b h) := by
  have hm := measurable_arrival_of_layers (W := W) (site_le_site_iff.mpr h) (by simpa using hw)
  exact (hm.sub measurable_const).sub measurable_const

end Layers

end LPP
