module

public import LPP.Directional.BracketFilter
public import LPP.Paths.Crossing
import Mathlib.Tactic.Linarith

/-!
# Deterministic crossing comparison for Busemann increments, p. 51

For northwest-ordered starting sites, passage differences decrease along a
layer from left to right. A ray from the first start gives a lower bound,
and a ray from the second start gives an upper bound. Reversing the order
of a vertical edge applies the same comparison to its negative.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology

namespace LPP.Directional
open Stationary Shape Landscape

variable {s : State} {x y z w : Site}

/-- Crossing paths, with the two uncrossed reachability conditions automatic. -/
theorem passage_difference_antitone (ω : Environment)
    (hxy : Northwest x y) (hzw : Northwest z w) (hx : x ≤ w) (hy : y ≤ z) :
    passageTo ω x w - passageTo ω y w ≤ passageTo ω x z - passageTo ω y z := by
  obtain ⟨hxz,hyw⟩ := hxy.uncross hzw hx hy
  simp only [passageTo, dite_eq_left hx, dite_eq_left hy, dite_eq_left hxz, dite_eq_left hyw]
  linarith only [passage_four_point ω hxy hzw hx hy]

theorem northwest_layer (hl : layer z = layer w) (hp : 0 < layer z)
    (hf : stepFraction z ≤ stepFraction w) : Northwest z w := by
  unfold stepFraction at hf
  rw [← hl, div_le_div_iff_of_pos_right (by exact_mod_cast hp)] at hf
  have he := Int.cast_le.mp hf
  unfold Northwest
  unfold layer at hl
  omega

theorem horizontal_antitone (ω : Environment)
    (hl : layer z = layer w) (hf : z.1 ≤ w.1) (hx : x ≤ w) (hy : east x ≤ z) :
    passageTo ω x w - passageTo ω (east x) w ≤
      passageTo ω x z - passageTo ω (east x) z :=
  passage_difference_antitone ω (by simp [Northwest, east])
    ⟨hf, by unfold layer at hl; omega⟩ hx hy

theorem vertical_monotone (ω : Environment)
    (hl : layer z = layer w) (hf : z.1 ≤ w.1) (hx : x ≤ z) (hy : north x ≤ w) :
    passageTo ω x z - passageTo ω (north x) z ≤
      passageTo ω x w - passageTo ω (north x) w := by
  have hb := passage_difference_antitone ω (show Northwest (north x) x by simp [Northwest, north])
    ⟨hf, by unfold layer at hl; omega⟩ hy hx
  linarith only [hb]

theorem ray_lower (hu : ∀ u, Update u s) (x : Site) (n : ℕ) (hy : y ≤ ray s x n) :
    increment s x y ≤ passageTo (weights s) x (ray s x n) - passageTo (weights s) y (ray s x n) := by
  obtain ⟨hx,he⟩ := ray_segment hu x 0 n
  change x ≤ ray s x n at hx
  change passage _ hx = increment s x (ray s x n) at he
  rw [passageTo, passageTo, dite_eq_left hx, dite_eq_left hy, he]
  exact le_sub_iff_add_le.mpr ((add_le_add le_rfl (passage_le_increment hu hy)).trans_eq
    (increment_add s _ _ _))

theorem ray_upper (hu : ∀ u, Update u s) (y : Site) (n : ℕ) (hx : x ≤ ray s y n) :
    passageTo (weights s) x (ray s y n) - passageTo (weights s) y (ray s y n) ≤
      increment s x y := by
  have hb := ray_lower hu _ _ hx
  unfold increment at hb ⊢
  linarith only [hb]

/-- Compare with a ray to the right, on the same layer as the test target. -/
theorem right_ray_lower (hu : ∀ u, Update u s) (hxy : Northwest x y) (hy : y ≤ z)
    {n : ℕ} (hr : Northwest z (ray s x n)) :
    increment s x y ≤ passageTo (weights s) x z - passageTo (weights s) y z := by
  have hx := (ray_prefix hu x n).choose.le
  exact (ray_lower hu _ _ (hxy.uncross hr hx hy).2).trans
    (passage_difference_antitone _ hxy hr hx hy)

theorem left_ray_upper (hu : ∀ u, Update u s) (hxy : Northwest x y) (hx : x ≤ z)
    {n : ℕ} (hr : Northwest (ray s y n) z) :
    passageTo (weights s) x z - passageTo (weights s) y z ≤ increment s x y := by
  have hy := (ray_prefix hu y n).choose.le
  exact (passage_difference_antitone _ hxy hr hx hy).trans
    (ray_upper hu _ _ (hxy.uncross hr hx hy).1)

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p q : ℝ}

/-- The ray through a start x, stopped on the antidiagonal of the target z.
The assigned stopping time is only used for layers at or above x. -/
def rayAt (s : State) (x z : Site) := ray s x (layer z - layer x).toNat

theorem layer_rayAt (hu : ∀ u, Update u s) (hx : layer x ≤ layer z) :
    layer (rayAt s x z) = layer z := by
  rw [rayAt, recovering_layer (recovering_ray hu x)]
  change ((layer z - layer x).toNat:ℤ) + layer x = layer z
  omega

theorem DirectedState.rayAt_tendsto (hs : DirectedState μ p s) (hμ : ConditionB μ)
    (hp : (∫ t, t ∂μ) < p) (x : Site) (q : ℝ) :
    Tendsto (rayAt s x) (contactFilter μ q) (contactFilter μ p) := by
  have ht : Tendsto (fun z => (layer z - layer x).toNat) (contactFilter μ q) atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [(layer_contact μ q).eventually (eventually_ge_atTop (b + layer x))]
      with z hz
    omega
  exact (hs.ray_tendsto hμ hp x).comp ht

theorem eventually_right_ray (hμ : ConditionB μ) (hp : (∫ t, t ∂μ) < p) (hpq : p < q)
    (ho : ∀ a ∈ contacts μ p, ∀ b ∈ contacts μ q, b < a)
    (hs : DirectedState μ p s) (x : Site) :
    ∀ᶠ z in contactFilter μ q, Northwest z (rayAt s x z) := by
  obtain ⟨c,hq,hp'⟩ := contact_separator hμ hp hpq ho
  filter_upwards [eventually_fraction isOpen_Iio hq, (hs.rayAt_tendsto hμ hp x q).eventually
    (eventually_fraction isOpen_Ioi hp'), (layer_contact μ q).eventually (eventually_gt_atTop 0),
    (layer_contact μ q).eventually (eventually_ge_atTop (layer x))] with z hz hr hpos hl
  exact northwest_layer (layer_rayAt hs.1 hl).symm hpos (le_trans
    (le_of_lt (mem_Iio.mp hz)) (le_of_lt (mem_Ioi.mp hr)))

theorem eventually_left_ray (hμ : ConditionB μ) (hp : (∫ t, t ∂μ) < p) (hpq : p < q)
    (ho : ∀ a ∈ contacts μ p, ∀ b ∈ contacts μ q, b < a)
    (hs : DirectedState μ q s) (y : Site) :
    ∀ᶠ z in contactFilter μ p, Northwest (rayAt s y z) z := by
  obtain ⟨c,hq,hp'⟩ := contact_separator hμ hp hpq ho
  filter_upwards [eventually_fraction isOpen_Ioi hp',
    (hs.rayAt_tendsto hμ (hp.trans hpq) y p).eventually (eventually_fraction isOpen_Iio hq),
    (layer_contact μ p).eventually (eventually_gt_atTop 0),
    (layer_contact μ p).eventually (eventually_ge_atTop (layer y))] with z hz hr hpos hl
  exact northwest_layer (layer_rayAt hs.1 hl) (by rwa [layer_rayAt hs.1 hl]) (le_trans
    (le_of_lt (mem_Iio.mp hr)) (le_of_lt (mem_Ioi.mp hz)))

end LPP.Directional
