module

public import LPP.Model.Weights
import Mathlib.Tactic.Linarith

/-!
# Monotonicity, changes of layers and positive association

The bounded-differences argument on p. 30 starts from `passage_change_one_layer`.
More generally, changing the weights by at most `c k` at layer `k` costs at most
the sum of these bounds over the counted layers. A shift constant on each layer
gives an exact identity. Positive association of two upper-tail events uses only
the product law.
-/

public section

open MeasureTheory Set

namespace LPP

variable {x y z w : Site} {ω η : Site → ℝ}

theorem Step.lt (e : Step x y) : x < y := by
  refine lt_of_le_of_ne e.le ?_
  rintro rfl
  have := e.layer_eq
  omega

/-- The final vertex does not contribute to the departure sum. -/
theorem Path.departure_mono_on (p : Path x y)
    (hle : ∀ v, x ≤ v → v < y → ω v ≤ η v) : p.departure ω ≤ p.departure η := by
  induction p with
  | nil => exact le_rfl
  | @cons x z y e p ih =>
    rw [Path.departure_cons, Path.departure_cons]
    exact add_le_add (hle x le_rfl (e.lt.trans_le p.le))
      (ih (fun v hl hu => hle v (e.le.trans hl) hu))

theorem Path.arrival_mono_on (p : Path x y)
    (hle : ∀ v, x < v → v ≤ y → ω v ≤ η v) : p.arrival ω ≤ p.arrival η := by
  induction p with
  | nil => exact le_rfl
  | @cons x z y e p ih =>
    rw [Path.arrival_cons, Path.arrival_cons]
    exact add_le_add (hle z e.lt p.le) (ih (fun v hl hu => hle v (e.lt.trans hl) hu))

theorem Path.monotone_departure (p : Path x y) : Monotone (fun ω : Site → ℝ => p.departure ω) :=
  fun _ _ hω => p.departure_mono_on (fun v _ _ => hω v)

theorem Path.monotone_arrival (p : Path x y) : Monotone (fun ω : Site → ℝ => p.arrival ω) :=
  fun _ _ hω => p.arrival_mono_on (fun v _ _ => hω v)

theorem passage_mono_on (h : x ≤ y) (hle : ∀ v, x ≤ v → v < y → ω v ≤ η v) :
    passage ω h ≤ passage η h := by
  obtain ⟨p, hp⟩ := exists_geodesic ω h
  exact hp.symm.trans_le ((p.departure_mono_on hle).trans (p.departure_le η))

theorem arrival_mono_on (h : x ≤ y) (hle : ∀ v, x < v → v ≤ y → ω v ≤ η v) :
    arrival ω h ≤ arrival η h := by
  obtain ⟨p, hp⟩ := exists_arrival_geodesic ω h
  exact hp.symm.trans_le ((p.arrival_mono_on hle).trans (p.arrival_le η))

theorem monotone_passage (h : x ≤ y) : Monotone (fun ω : Site → ℝ => passage ω h) :=
  fun _ _ hω => passage_mono_on h (fun v _ _ => hω v)

theorem monotone_arrival (h : x ≤ y) : Monotone (fun ω : Site → ℝ => arrival ω h) :=
  fun _ _ hω => arrival_mono_on h (fun v _ _ => hω v)

theorem Path.departure_nonneg (p : Path x y) (hω : ∀ v, 0 ≤ ω v) : 0 ≤ p.departure ω := by
  induction p with
  | nil => exact le_rfl
  | cons e p ih => exact add_nonneg (hω _) ih

theorem Path.arrival_nonneg (p : Path x y) (hω : ∀ v, 0 ≤ ω v) : 0 ≤ p.arrival ω := by
  induction p with
  | nil => exact le_rfl
  | cons e p ih => exact add_nonneg (hω _) ih

theorem passage_nonneg (hω : ∀ v, 0 ≤ ω v) (h : x ≤ y) : 0 ≤ passage ω h := by
  obtain ⟨p⟩ := Path.nonempty_iff.mpr h
  exact (p.departure_nonneg hω).trans (p.departure_le ω)

theorem arrival_nonneg (hω : ∀ v, 0 ≤ ω v) (h : x ≤ y) : 0 ≤ arrival ω h := by
  obtain ⟨p⟩ := Path.nonempty_iff.mpr h
  exact (p.arrival_nonneg hω).trans (p.arrival_le ω)

/-- Endpoint comparison for rounding displacements in the uniform shape argument, p. 30. -/
theorem passage_mono_end (hω : ∀ v, 0 ≤ ω v) (h : x ≤ y) (k : y ≤ z) :
    passage ω h ≤ passage ω (h.trans k) :=
  (le_add_of_nonneg_right (passage_nonneg hω k)).trans (passage_superadditive ω h k)

theorem passage_antitone_start (hω : ∀ v, 0 ≤ ω v) (h : x ≤ y) (k : y ≤ z) :
    passage ω k ≤ passage ω (h.trans k) :=
  (le_add_of_nonneg_left (passage_nonneg hω h)).trans (passage_superadditive ω h k)

section Layers

variable (ω : Site → ℝ) (c : ℤ → ℝ)

/-- Every path counts exactly one departure vertex on each layer of `[layer x, layer y)`. -/
theorem Path.departure_add_layers (p : Path x y) :
    p.departure (fun v => ω v + c (layer v)) =
      p.departure ω + ∑ k ∈ Finset.Ico (layer x) (layer y), c k := by
  induction p with
  | nil => simp
  | @cons x z y e p ih =>
    have he := e.layer_eq
    have hm := layer_mono p.le
    have hI : Finset.Ico (layer x) (layer y) =
        insert (layer x) (Finset.Ico (layer z) (layer y)) := by
      ext k
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    have hn : layer x ∉ Finset.Ico (layer z) (layer y) := by
      rw [Finset.mem_Ico]
      omega
    rw [Path.departure_cons, Path.departure_cons, ih, hI, Finset.sum_insert hn]
    ac_rfl

theorem passage_add_layers (h : x ≤ y) :
    passage (fun v => ω v + c (layer v)) h =
      passage ω h + ∑ k ∈ Finset.Ico (layer x) (layer y), c k := by
  obtain ⟨p, hp⟩ := exists_geodesic ω h
  obtain ⟨q, hq⟩ := exists_geodesic (fun v => ω v + c (layer v)) h
  have he := p.departure_le (fun v => ω v + c (layer v))
  rw [Path.departure_add_layers, hp] at he
  rw [Path.departure_add_layers] at hq
  linarith only [he, hq, q.departure_le ω]

end Layers

theorem abs_passage_sub_le_sum (h : x ≤ y) (c : ℤ → ℝ)
    (hc : ∀ v, x ≤ v → v < y → |ω v - η v| ≤ c (layer v)) :
    |passage ω h - passage η h| ≤ ∑ k ∈ Finset.Ico (layer x) (layer y), c k := by
  have h₁ : passage ω h ≤ passage (fun v => η v + c (layer v)) h := by
    apply passage_mono_on
    intro v hl hu
    linarith only [(abs_sub_le_iff.mp (hc v hl hu)).1]
  have h₂ : passage η h ≤ passage (fun v => ω v + c (layer v)) h := by
    apply passage_mono_on
    intro v hl hu
    linarith only [(abs_sub_le_iff.mp (hc v hl hu)).2]
  rw [passage_add_layers] at h₁ h₂
  exact abs_sub_le_iff.mpr ⟨by linarith only [h₁], by linarith only [h₂]⟩

private theorem abs_sub_le_one {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    |a - b| ≤ 1 :=
  abs_sub_le_iff.mpr ⟨(sub_le_self _ hb.1).trans ha.2, (sub_le_self _ ha.1).trans hb.2⟩

/-- Only changed layers inside the departure interval count. -/
theorem passage_change_layers (h : x ≤ y) (S : Set ℤ) [DecidablePred (· ∈ S)]
    (hω : ∀ v, ω v ∈ Icc (0 : ℝ) 1) (hη : ∀ v, η v ∈ Icc (0 : ℝ) 1)
    (hoff : ∀ v, layer v ∉ S → ω v = η v) :
    |passage ω h - passage η h| ≤
      ((Finset.Ico (layer x) (layer y)).filter (· ∈ S)).card := by
  rw [← Finset.sum_boole]
  apply abs_passage_sub_le_sum
  intro v _ _
  by_cases hv : layer v ∈ S
  · simpa only [ite_eq_left hv] using abs_sub_le_one (hω v) (hη v)
  · simp [hv, hoff v hv]

/-- Replacing an entire antidiagonal changes last passage by at most one, p. 30. -/
theorem passage_change_one_layer (h : x ≤ y) (k : ℤ)
    (hω : ∀ v, ω v ∈ Icc (0 : ℝ) 1) (hη : ∀ v, η v ∈ Icc (0 : ℝ) 1)
    (hoff : ∀ v, layer v ≠ k → ω v = η v) :
    |passage ω h - passage η h| ≤ 1 := by
  have he := passage_change_layers h {k} hω hη hoff
  rw [← Finset.sum_boole] at he
  simp only [Set.mem_singleton_iff, Finset.sum_ite_eq'] at he
  exact he.trans (by split <;> simp)

section Harris

variable (μ : Measure ℝ) [IsProbabilityMeasure μ]

/-- Harris' inequality for two passage events. The two rectangles may overlap arbitrarily. -/
theorem passage_harris (h : x ≤ y) (k : z ≤ w) {A B : Set ℝ}
    (ha : IsUpperSet A) (hb : IsUpperSet B) (hma : MeasurableSet A) (hmb : MeasurableSet B) :
    (iid μ).real {ω | passage ω h ∈ A} * (iid μ).real {ω | passage ω k ∈ B} ≤
      (iid μ).real ({ω | passage ω h ∈ A} ∩ {ω | passage ω k ∈ B}) :=
  AhlbergHoffman.Strict.Percolation.infinitePi_harris (X := fun _ : Site => ℝ) (fun _ => μ)
    (ha.preimage (monotone_passage h)) (hb.preimage (monotone_passage k))
    (hma.preimage (measurable_passage h)) (hmb.preimage (measurable_passage k))

theorem passage_upper_tail_harris (h : x ≤ y) (k : z ≤ w) (a b : ℝ) :
    (iid μ).real {ω | a ≤ passage ω h} * (iid μ).real {ω | b ≤ passage ω k} ≤
      (iid μ).real {ω | a ≤ passage ω h ∧ b ≤ passage ω k} :=
  passage_harris μ h k (IsUpperSet.Ici a) (IsUpperSet.Ici b) measurableSet_Ici measurableSet_Ici

theorem passage_strict_upper_tail_harris (h : x ≤ y) (k : z ≤ w) (a b : ℝ) :
    (iid μ).real {ω | a < passage ω h} * (iid μ).real {ω | b < passage ω k} ≤
      (iid μ).real {ω | a < passage ω h ∧ b < passage ω k} :=
  passage_harris μ h k (IsUpperSet.Ioi a) (IsUpperSet.Ioi b) measurableSet_Ioi measurableSet_Ioi

end Harris

end LPP
