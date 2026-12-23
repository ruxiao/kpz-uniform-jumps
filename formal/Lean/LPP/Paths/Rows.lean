module

public import LPP.Paths.Measurable
import Mathlib.Tactic.Linarith

/-!
# Pieces in consecutive rows

For a nonempty piece from `x` to `y`, the slab of §3.3 is
`[x.2, y.2 + 1)`. Formula (3.3) counts both endpoints. Appending an upward step
turns the score into a centered departure sum. A zero-height connection is the
zero-step path with its centered departure score.
-/

@[expose] public section

namespace LPP

variable {x y z : Site}

theorem step_north (x : Site) : Step x (north x) := Or.inr rfl

/-- Extend a piece to first entrance into the next row. -/
def Path.extendNorth (a : Path x y) : Path x (north y) :=
  a.append (Path.cons (step_north y) (Path.nil (north y)))

noncomputable section

variable (ω : Site → ℝ) (p q : ℝ)

def Path.centeredDeparture (a : Path x y) : ℝ :=
  a.departure ω - p * ((y.1 : ℝ) - x.1) - q * ((y.2 : ℝ) - x.2)

/-- The centered arrival score of §7 in station and layer coordinates. -/
def Path.centeredArrival (ω : Site → ℝ) (d b : ℝ) (a : Path x y) : ℝ :=
  a.arrival ω - d * ((y.1 : ℝ) - x.1) - b * ((layer y : ℝ) - layer x)

/-- Formula (3.3) for a nonempty piece, p. 36. -/
def Path.rowScore (a : Path x y) : ℝ :=
  a.departure ω + ω y - p * ((y.1 : ℝ) - x.1) - q * ((y.2 : ℝ) + 1 - x.2)

@[simp] theorem Path.centeredDeparture_nil (x : Site) :
    (Path.nil x).centeredDeparture ω p q = 0 := by
  simp [Path.centeredDeparture]

theorem Path.centeredDeparture_append (a : Path x y) (b : Path y z) :
    (a.append b).centeredDeparture ω p q =
      a.centeredDeparture ω p q + b.centeredDeparture ω p q := by
  simp only [Path.centeredDeparture, Path.departure_append]
  linarith

theorem Path.centeredArrival_append (d b : ℝ) (a : Path x y) (c : Path y z) :
    (a.append c).centeredArrival ω d b =
      a.centeredArrival ω d b + c.centeredArrival ω d b := by
  simp only [Path.centeredArrival, Path.arrival_append]
  linarith

theorem Path.rowScore_eq_centeredDeparture (a : Path x y) :
    a.rowScore ω p q = a.extendNorth.centeredDeparture ω p q := by
  rw [Path.rowScore, Path.centeredDeparture, Path.extendNorth, Path.departure_append,
    Path.departure_cons, Path.departure_nil, add_zero]
  simp [north]

theorem Path.rowScore_append (a : Path x y) (c : Path (north y) z) :
    (a.extendNorth.append c).rowScore ω p q = a.rowScore ω p q + c.rowScore ω p q := by
  rw [a.rowScore_eq_centeredDeparture]
  simp only [Path.rowScore, Path.centeredDeparture, Path.departure_append]
  linarith

/-- The change of centering from §7, p. 87, with `d = p - q` and `b = q`. -/
theorem Path.rowScore_eq_centeredArrival (a : Path x y) :
    a.rowScore ω p q = a.centeredArrival ω (p - q) q + ω x - q := by
  simp only [Path.rowScore, Path.centeredArrival, Path.arrival_eq_departure, layer, Int.cast_add]
  linarith

theorem kernel_eq_geodesic_score (d b : ℝ) {s t i j : ℤ} (h : Communicate s t i j)
    {a : Path (site i s) (site j t)} (ha : a.IsGeodesic ω) :
    kernel ω d b h = a.centeredArrival ω d b := by
  have he := (a.isGeodesic_iff_arrival ω).mp ha
  simp only [kernel, Path.centeredArrival, layer_site, he]
  rfl

/-- Optimal nonempty piece between specified vertices. -/
def rowValue (h : x ≤ y) : ℝ :=
  passage ω h + ω y - p * ((y.1 : ℝ) - x.1) - q * ((y.2 : ℝ) + 1 - x.2)

theorem Path.rowScore_le (a : Path x y) : a.rowScore ω p q ≤ rowValue ω p q a.le := by
  unfold Path.rowScore rowValue
  linarith only [a.departure_le ω]

theorem exists_optimal_piece (h : x ≤ y) :
    ∃ a : Path x y, a.rowScore ω p q = rowValue ω p q h := by
  obtain ⟨a, ha⟩ := exists_geodesic ω h
  exact ⟨a, by rw [Path.rowScore, rowValue, ha]⟩

theorem rowValue_superadditive (h : x ≤ y) (k : north y ≤ z) :
    rowValue ω p q h + rowValue ω p q k ≤
      rowValue ω p q (h.trans ((step_north y).le.trans k)) := by
  obtain ⟨a, ha⟩ := exists_optimal_piece ω p q h
  obtain ⟨b, hb⟩ := exists_optimal_piece ω p q k
  rw [← ha, ← hb, ← Path.rowScore_append]
  exact (a.extendNorth.append b).rowScore_le ω p q

/-- Pathwise inequality used before taking expectations in (3.4), p. 37. -/
theorem rowValue_le_passage (h : x ≤ y) :
    rowValue ω p q h ≤ passage ω (h.trans (step_north y).le)
      - p * ((y.1 : ℝ) - x.1) - q * ((y.2 : ℝ) + 1 - x.2) := by
  obtain ⟨a, ha⟩ := exists_optimal_piece ω p q h
  rw [← ha, Path.rowScore_eq_centeredDeparture, Path.centeredDeparture]
  have he := a.extendNorth.departure_le ω
  simp only [north, Int.cast_add, Int.cast_one] at *
  linarith only [he]

/-- The quantity `Rᵐᵢ(j)` on p. 36, restricted to reachable endpoints. -/
def endpointValue {m i j : ℤ} (hm : 0 < m) (h : i ≤ j) : ℝ :=
  rowValue ω p q (x := (i, 0)) (y := (j, m - 1)) ⟨h, by change 0 ≤ m - 1; omega⟩

/-- The pathwise exchange behind convexity in the displacement, p. 37. -/
theorem endpointValue_four_point {m i i' j j' : ℤ}
    (hm : 0 < m) (hi : i ≤ i') (h : i' ≤ j) (hj : j ≤ j') :
    endpointValue ω p q hm (hi.trans (h.trans hj)) + endpointValue ω p q hm h ≤
      endpointValue ω p q hm (hi.trans h) + endpointValue ω p q hm (h.trans hj) := by
  have hrow : (0 : ℤ) ≤ m - 1 := by omega
  have he := passage_four_point ω (x := (i, 0)) (z := (i', 0))
    (w := (j, m - 1)) (y := (j', m - 1))
    ⟨hi, le_rfl⟩ ⟨hj, le_rfl⟩ ⟨hi.trans (h.trans hj), hrow⟩ ⟨h, hrow⟩
  simp only [endpointValue, rowValue]
  linarith only [he]

end

section Measurability

variable {Ω : Type*} [MeasurableSpace Ω] {W : Ω → Site → ℝ}

theorem Path.measurable_departure_of_rows (a : Path x y)
    (hw : ∀ v : Site, x.2 ≤ v.2 → v.2 ≤ y.2 → Measurable (fun ω => W ω v)) :
    Measurable (fun ω => a.departure (W ω)) := by
  induction a with
  | nil => exact measurable_const
  | @cons x z y e a ih =>
    simp only [Path.departure_cons]
    exact (hw x le_rfl (e.le.2.trans a.le.2)).add
      (ih (fun v hl hu => hw v (e.le.2.trans hl) hu))

theorem measurable_rowValue_of_rows (p q : ℝ) (h : x ≤ y)
    (hw : ∀ v : Site, x.2 ≤ v.2 → v.2 ≤ y.2 → Measurable (fun ω => W ω v)) :
    Measurable (fun ω => rowValue (W ω) p q h) := by
  have hm : Measurable (fun ω => passage (W ω) h) :=
    Measurable.iSup (f := fun a : Path x y => fun ω => a.departure (W ω))
      (fun a => a.measurable_departure_of_rows hw)
  exact ((hm.add (hw y h.2 le_rfl)).sub measurable_const).sub measurable_const

end Measurability

end LPP
