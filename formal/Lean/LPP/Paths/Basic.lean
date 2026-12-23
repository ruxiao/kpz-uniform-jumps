module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Basic.Finite.Sum
public import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Tactic.Linarith

/-!
# Directed lattice paths and last passage

We use the conventions of *Strong KPZ universality for the last-passage percolation*,
p. 2. The two passage values take an explicit proof of reachability. All results
below are deterministic and allow arbitrary real weights and ties.
-/

@[expose] public section

namespace LPP

abbrev Site := ℤ × ℤ

def layer (x : Site) : ℤ := x.1 + x.2

/-- The point at station `i` of layer `s`. -/
def site (i s : ℤ) : Site := (i, s - i)

@[simp] theorem layer_site (i s : ℤ) : layer (site i s) = s := by
  simp [site, layer]

@[simp] theorem site_layer (x : Site) : site x.1 (layer x) = x := by
  simp [site, layer]

def Communicate (s t i j : ℤ) : Prop := 0 ≤ j - i ∧ j - i ≤ t - s

theorem site_le_site_iff {s t i j : ℤ} :
    site i s ≤ site j t ↔ Communicate s t i j := by
  simp only [site, Prod.le_def, Communicate]
  omega

def east (x : Site) : Site := (x.1 + 1, x.2)

def north (x : Site) : Site := (x.1, x.2 + 1)

def Step (x y : Site) : Prop := y = east x ∨ y = north x

variable {x y z w : Site}

theorem Step.le (e : Step x y) : x ≤ y := by
  rcases e with rfl | rfl <;> simp [Prod.le_def, east, north]

theorem Step.layer_eq (e : Step x y) : layer y = layer x + 1 := by
  rcases e with rfl | rfl <;> simp only [east, north, layer] <;> omega

theorem layer_mono (h : x ≤ y) : layer x ≤ layer y :=
  add_le_add h.1 h.2

/-- The indices are the initial and final vertices. The empty path has zero steps. -/
inductive Path : Site → Site → Type
  | nil (x : Site) : Path x x
  | cons {x z y : Site} (e : Step x z) (tail : Path z y) : Path x y

namespace Path

theorem le (p : Path x y) : x ≤ y := by
  induction p with
  | nil => exact le_rfl
  | cons e _ ih => exact e.le.trans ih

theorem eq_nil (p : Path x x) : p = nil x := by
  cases p with
  | nil => rfl
  | cons e q =>
    have := layer_mono q.le
    have := e.layer_eq
    omega

private theorem nonempty_of_bound (n : ℕ) (h : x ≤ y) (hn : layer y - layer x < n) :
    Nonempty (Path x y) := by
  induction n generalizing x with
  | zero => have := layer_mono h; omega
  | succ n ih =>
    by_cases hxy : x = y
    · subst y
      exact ⟨nil x⟩
    have h₁ := h.1
    have h₂ := h.2
    by_cases hx : x.1 < y.1
    · have e : Step x (east x) := Or.inl rfl
      obtain ⟨q⟩ := ih (x := east x) ⟨by change x.1 + 1 ≤ y.1; omega, h₂⟩
        (by rw [e.layer_eq]; omega)
      exact ⟨cons e q⟩
    · have hy : x.2 < y.2 := by
        by_contra! hy
        exact hxy (Prod.ext (by omega) (by omega))
      have e : Step x (north x) := Or.inr rfl
      obtain ⟨q⟩ := ih (x := north x) ⟨h₁, by change x.2 + 1 ≤ y.2; omega⟩
        (by rw [e.layer_eq]; omega)
      exact ⟨cons e q⟩

theorem nonempty_iff : Nonempty (Path x y) ↔ x ≤ y :=
  ⟨fun ⟨p⟩ => p.le, fun h => nonempty_of_bound ((layer y - layer x).toNat + 1) h (by omega)⟩

theorem nonempty_site_iff {s t i j : ℤ} :
    Nonempty (Path (site i s) (site j t)) ↔ Communicate s t i j :=
  nonempty_iff.trans site_le_site_iff

/-- Every path is empty or starts with one of two possible steps. -/
private def fromFirst (x y : Site) :
    PLift (x = y) ⊕ Path (east x) y ⊕ Path (north x) y → Path x y
  | .inl ⟨h⟩ => h ▸ nil x
  | .inr (.inl p) => cons (Or.inl rfl) p
  | .inr (.inr p) => cons (Or.inr rfl) p

private theorem fromFirst_surjective (x y : Site) : Function.Surjective (fromFirst x y) := by
  intro p
  cases p with
  | nil => exact ⟨.inl ⟨rfl⟩, rfl⟩
  | cons e p =>
    rcases e with rfl | rfl
    · exact ⟨.inr (.inl p), rfl⟩
    · exact ⟨.inr (.inr p), rfl⟩

private theorem finite_of_bound (n : ℕ) (hn : layer y - layer x < n) : Finite (Path x y) := by
  induction n generalizing x with
  | zero =>
    have : IsEmpty (Path x y) := ⟨fun p => by have := layer_mono p.le; omega⟩
    infer_instance
  | succ n ih =>
    have hEast : Finite (Path (east x) y) := ih (by simp only [layer, east] at *; omega)
    have hNorth : Finite (Path (north x) y) := ih (by simp only [layer, north] at *; omega)
    exact Finite.of_surjective _ (fromFirst_surjective x y)

instance (x y : Site) : Finite (Path x y) :=
  finite_of_bound ((layer y - layer x).toNat + 1) (by omega)

def length : {x y : Site} → Path x y → ℕ
  | _, _, .nil _ => 0
  | _, _, .cons _ p => p.length + 1

theorem length_eq (p : Path x y) : (p.length : ℤ) = layer y - layer x := by
  induction p with
  | nil => simp [length]
  | cons e p ih =>
    rw [length, Nat.cast_add, Nat.cast_one, ih, e.layer_eq]
    omega

def append : {x y : Site} → Path x y → Path y z → Path x z
  | _, _, .nil _, q => q
  | _, _, .cons e p, q => .cons e (p.append q)

@[simp] theorem nil_append (p : Path x y) : (nil x).append p = p := rfl

@[simp] theorem append_nil (p : Path x y) : p.append (nil y) = p := by
  induction p with
  | nil => rfl
  | cons e p ih => rw [append, ih]

theorem append_assoc (p : Path x y) (q : Path y z) (r : Path z w) :
    (p.append q).append r = p.append (q.append r) := by
  induction p with
  | nil => rfl
  | cons e p ih => rw [append, append, ih, append]

noncomputable section

/-- Sum over the vertices from which a step departs. -/
def departure (ω : Site → ℝ) : {x y : Site} → Path x y → ℝ
  | _, _, .nil _ => 0
  | x, _, .cons _ p => ω x + p.departure ω

/-- Sum over the vertices at which a step arrives. -/
def arrival (ω : Site → ℝ) : {x y : Site} → Path x y → ℝ
  | _, _, .nil _ => 0
  | _, _, @cons _ z _ _ p => ω z + p.arrival ω

variable (ω : Site → ℝ)

@[simp] theorem departure_nil (x : Site) : (nil x).departure ω = 0 := rfl
@[simp] theorem arrival_nil (x : Site) : (nil x).arrival ω = 0 := rfl

@[simp] theorem departure_cons (e : Step x z) (p : Path z y) :
    (cons e p).departure ω = ω x + p.departure ω := rfl

@[simp] theorem arrival_cons (e : Step x z) (p : Path z y) :
    (cons e p).arrival ω = ω z + p.arrival ω := rfl

@[simp] theorem departure_append (p : Path x y) (q : Path y z) :
    (p.append q).departure ω = p.departure ω + q.departure ω := by
  induction p with
  | nil => simp
  | cons e p ih => simp only [append, departure_cons, ih, add_assoc]

@[simp] theorem arrival_append (p : Path x y) (q : Path y z) :
    (p.append q).arrival ω = p.arrival ω + q.arrival ω := by
  induction p with
  | nil => simp
  | cons e p ih => simp only [append, arrival_cons, ih, add_assoc]

theorem arrival_eq_departure (p : Path x y) :
    p.arrival ω = p.departure ω + ω y - ω x := by
  induction p with
  | nil => simp
  | cons e p ih =>
    rw [arrival_cons, departure_cons]
    linarith only [ih]

end

end Path

noncomputable section

variable (ω : Site → ℝ)

/-- Departure-weight last passage. The proof argument rules out empty path families. -/
def passage {x y : Site} (_h : x ≤ y) : ℝ :=
  ⨆ p : Path x y, p.departure ω

/-- Arrival-weight last passage for the same endpoints. -/
def arrival {x y : Site} (_h : x ≤ y) : ℝ :=
  ⨆ p : Path x y, p.arrival ω

theorem Path.departure_le (p : Path x y) : p.departure ω ≤ passage ω p.le :=
  le_ciSup (Set.finite_range (fun q : Path x y => q.departure ω)).bddAbove p

theorem Path.arrival_le (p : Path x y) : p.arrival ω ≤ LPP.arrival ω p.le :=
  le_ciSup (Set.finite_range (fun q : Path x y => q.arrival ω)).bddAbove p

theorem exists_geodesic (h : x ≤ y) : ∃ p : Path x y, p.departure ω = passage ω h := by
  have := Path.nonempty_iff.mpr h
  exact exists_eq_ciSup_of_finite (f := fun p : Path x y => p.departure ω)

theorem exists_arrival_geodesic (h : x ≤ y) : ∃ p : Path x y, p.arrival ω = arrival ω h := by
  have := Path.nonempty_iff.mpr h
  exact exists_eq_ciSup_of_finite (f := fun p : Path x y => p.arrival ω)

@[simp] theorem passage_self (x : Site) : passage ω (le_refl x) = 0 := by
  obtain ⟨p, hp⟩ := exists_geodesic ω (le_refl x)
  rw [← hp, p.eq_nil, Path.departure_nil]

theorem arrival_eq_passage (h : x ≤ y) :
    arrival ω h = passage ω h + ω y - ω x := by
  obtain ⟨p, hp⟩ := exists_geodesic ω h
  obtain ⟨q, hq⟩ := exists_arrival_geodesic ω h
  have he := p.arrival_le ω
  rw [p.arrival_eq_departure, hp] at he
  rw [q.arrival_eq_departure] at hq
  linarith only [he, hq, q.departure_le ω]

@[simp] theorem arrival_self (x : Site) : arrival ω (le_refl x) = 0 := by
  simp [arrival_eq_passage]

/-- A geodesic can be specified using either endpoint convention. -/
def Path.IsGeodesic (p : Path x y) : Prop := p.departure ω = passage ω p.le

theorem Path.isGeodesic_iff_arrival (p : Path x y) :
    p.IsGeodesic ω ↔ p.arrival ω = LPP.arrival ω p.le := by
  simp only [Path.IsGeodesic, p.arrival_eq_departure, arrival_eq_passage,
    sub_left_inj, add_left_inj]

/-- The deterministic concatenation inequality used in §3.1, p. 29. -/
theorem passage_superadditive (h : x ≤ y) (k : y ≤ z) :
    passage ω h + passage ω k ≤ passage ω (h.trans k) := by
  obtain ⟨p, hp⟩ := exists_geodesic ω h
  obtain ⟨q, hq⟩ := exists_geodesic ω k
  rw [← hp, ← hq, ← Path.departure_append]
  exact (p.append q).departure_le ω

theorem arrival_superadditive (h : x ≤ y) (k : y ≤ z) :
    arrival ω h + arrival ω k ≤ arrival ω (h.trans k) := by
  obtain ⟨p, hp⟩ := exists_arrival_geodesic ω h
  obtain ⟨q, hq⟩ := exists_arrival_geodesic ω k
  rw [← hp, ← hq, ← Path.arrival_append]
  exact (p.append q).arrival_le ω

end

end LPP
