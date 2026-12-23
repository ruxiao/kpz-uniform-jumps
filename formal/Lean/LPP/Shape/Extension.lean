module

public import LPP.Shape.Expectation
public import Mathlib.Analysis.Convex.Continuous
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Shape on the nonnegative real quadrant, pp. 29–30

Flooring both coordinates of a real ray produces a superadditive sequence
of lattice shape values. Fekete's lemma thus constructs the extension without
choosing denominators for rational points. The entropy estimate is only
needed to prove continuity at a nonzero boundary point.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology

namespace LPP.Shape

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {u v : Site} {z w : ℝ × ℝ}

theorem shape_mono (hμ : ConditionB μ) (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u ≤ v) :
    g μ hu ≤ g μ hv := by
  have hd := sub_nonneg.mpr huv
  have h := (le_add_of_nonneg_right (shape_mem_Icc hμ hd).1).trans (shape_add hμ hu hd)
  simpa only [add_comm u, sub_add_cancel] using h

def latticeFloor (z : ℝ × ℝ) : Site := (⌊z.1⌋₊, ⌊z.2⌋₊)

theorem latticeFloor_nonneg (z : ℝ × ℝ) : 0 ≤ latticeFloor z :=
  ⟨Int.natCast_nonneg _, Int.natCast_nonneg _⟩

theorem latticeFloor_mono : Monotone latticeFloor := fun _ _ h =>
  ⟨Int.ofNat_le.mpr (Nat.floor_mono h.1), Int.ofNat_le.mpr (Nat.floor_mono h.2)⟩

private theorem floor_sum {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ⌊x⌋₊ + ⌊y⌋₊ ≤ ⌊x + y⌋₊ :=
  Nat.le_floor (by rw [Nat.cast_add]; exact add_le_add (Nat.floor_le hx) (Nat.floor_le hy))

theorem latticeFloor_add (hz : 0 ≤ z) (hw : 0 ≤ w) :
    latticeFloor z + latticeFloor w ≤ latticeFloor (z + w) := by
  constructor
  · change (⌊z.1⌋₊ : ℤ) + ⌊w.1⌋₊ ≤ (⌊z.1 + w.1⌋₊ : ℤ)
    exact_mod_cast floor_sum hz.1 hw.1
  · change (⌊z.2⌋₊ : ℤ) + ⌊w.2⌋₊ ≤ (⌊z.2 + w.2⌋₊ : ℤ)
    exact_mod_cast floor_sum hz.2 hw.2

def lowerShape (μ : Measure ℝ) [IsProbabilityMeasure μ] (z : ℝ × ℝ) : ℝ :=
  g μ (latticeFloor_nonneg z)

theorem lowerShape_mono (hμ : ConditionB μ) : Monotone (lowerShape μ) :=
  fun _ _ h => shape_mono hμ _ _ (latticeFloor_mono h)

theorem lowerShape_add (hμ : ConditionB μ) (hz : 0 ≤ z) (hw : 0 ≤ w) :
    lowerShape μ z + lowerShape μ w ≤ lowerShape μ (z + w) :=
  (shape_add hμ _ _).trans (shape_mono hμ _ _ (latticeFloor_add hz hw))

theorem lowerShape_mem (hμ : ConditionB μ) (hz : 0 ≤ z) :
    lowerShape μ z ∈ Icc (0 : ℝ) (z.1 + z.2) := by
  have h := shape_mem_Icc hμ (latticeFloor_nonneg z)
  refine ⟨h.1, h.2.trans ?_⟩
  simpa [layer, latticeFloor] using add_le_add (Nat.floor_le hz.1) (Nat.floor_le hz.2)

def realShape (μ : Measure ℝ) [IsProbabilityMeasure μ] (z : ℝ × ℝ) : ℝ :=
  sSup ((fun n : ℕ => lowerShape μ ((n : ℝ) • z) / n) '' Ici 1)

private theorem dilate_nonneg (hz : 0 ≤ z) {a : ℝ} (ha : 0 ≤ a) : 0 ≤ a • z :=
  ⟨mul_nonneg ha hz.1, mul_nonneg ha hz.2⟩

theorem realShape_tendsto (hμ : ConditionB μ) (hz : 0 ≤ z) :
    Tendsto (fun n : ℕ => lowerShape μ ((n : ℝ) • z) / n) atTop (𝓝 (realShape μ z)) := by
  have hs : Subadditive (fun n : ℕ => -lowerShape μ ((n : ℝ) • z)) := by
    intro m n
    simp only [Nat.cast_add, add_smul, ← neg_add]
    exact neg_le_neg (lowerShape_add hμ (dilate_nonneg hz (Nat.cast_nonneg m))
      (dilate_nonneg hz (Nat.cast_nonneg n)))
  have hb : BddBelow (range fun n : ℕ => -lowerShape μ ((n : ℝ) • z) / n) := by
    refine ⟨-(z.1 + z.2), ?_⟩
    rintro _ ⟨n, rfl⟩
    simp only [neg_div, neg_le_neg_iff]
    rcases n.eq_zero_or_pos with rfl | hn
    · simpa using add_nonneg hz.1 hz.2
    rw [div_le_iff₀ (Nat.cast_pos.mpr hn), mul_comm, mul_add]
    exact (lowerShape_mem hμ (dilate_nonneg hz (Nat.cast_nonneg n))).2
  have he : hs.lim = -realShape μ z := by
    rw [Subadditive.lim, realShape, ← Real.sInf_neg, ← Set.image_neg_eq_neg, Set.image_image]
    simp only [neg_div]
  simpa only [he, neg_div, neg_neg] using (hs.tendsto_lim hb).neg

theorem realShape_mem (hμ : ConditionB μ) (hz : 0 ≤ z) :
    realShape μ z ∈ Icc (0 : ℝ) (z.1 + z.2) := by
  apply isClosed_Icc.mem_of_tendsto (realShape_tendsto hμ hz)
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have ht := lowerShape_mem hμ (dilate_nonneg hz (Nat.cast_nonneg n))
  refine ⟨div_nonneg ht.1 (Nat.cast_nonneg n), ?_⟩
  rw [div_le_iff₀ (Nat.cast_pos.mpr hn), mul_comm, mul_add]
  exact ht.2

theorem realShape_zero (hμ : ConditionB μ) : realShape μ 0 = 0 := by
  simpa using realShape_mem hμ (le_refl (0 : ℝ × ℝ))

theorem realShape_add (hμ : ConditionB μ) (hz : 0 ≤ z) (hw : 0 ≤ w) :
    realShape μ z + realShape μ w ≤ realShape μ (z + w) := by
  refine le_of_tendsto_of_tendsto' ((realShape_tendsto hμ hz).add (realShape_tendsto hμ hw))
    (realShape_tendsto hμ (add_nonneg hz hw)) fun n => ?_
  rw [← add_div, smul_add]
  exact div_le_div_of_nonneg_right (lowerShape_add hμ (dilate_nonneg hz (Nat.cast_nonneg n))
    (dilate_nonneg hw (Nat.cast_nonneg n))) (Nat.cast_nonneg n)

theorem floor_ratio {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun n : ℕ => (⌊(n : ℝ) * x⌋₊ : ℝ) / n) atTop (𝓝 x) := by
  have hl : Tendsto (fun n : ℕ => x - 1 / n) atTop (𝓝 (x - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  rw [sub_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hp : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [le_div_iff₀ hp, sub_mul, div_mul_cancel₀ _ hp.ne', mul_comm x]
    exact sub_le_iff_le_add.mpr (Nat.lt_floor_add_one _).le
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    rw [div_le_iff₀ (Nat.cast_pos.mpr hn), mul_comm x]
    exact Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) hx)

private theorem realShape_ge_smul (hμ : ConditionB μ) (hz : 0 ≤ z) {a : ℝ} (ha : 0 < a) :
    a * realShape μ z ≤ realShape μ (a • z) := by
  let k (n : ℕ) := ⌊(n : ℝ) * a⌋₊
  have hk : Tendsto (fun n => (k n : ℝ) / n) atTop (𝓝 a) := floor_ratio ha.le
  have hkt : Tendsto k atTop atTop := by
    refine (tendsto_natCast_atTop_iff (R := ℝ)).mp ?_
    refine (hk.pos_mul_atTop ha tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_ne_atTop (0 : ℕ)] with n hn
    exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hn)
  refine le_of_tendsto_of_tendsto (hk.mul ((realShape_tendsto hμ hz).comp hkt))
    (realShape_tendsto hμ (dilate_nonneg hz ha.le)) ?_
  filter_upwards [hkt.eventually (eventually_gt_atTop 0)] with n hn
  simp only [Function.comp_apply, smul_smul]
  rw [div_mul_div_comm, mul_comm (n : ℝ) (k n : ℝ), mul_div_mul_left _
    _ (Nat.cast_ne_zero.mpr hn.ne')]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have hb : (k n : ℝ) ≤ n * a := Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) ha.le)
  exact lowerShape_mono hμ ⟨mul_le_mul_of_nonneg_right hb hz.1, mul_le_mul_of_nonneg_right hb hz.2⟩

theorem realShape_smul (hμ : ConditionB μ) (a : ℝ) (ha : 0 ≤ a) (z : ℝ × ℝ) (hz : 0 ≤ z) :
    realShape μ (a • z) = a * realShape μ z := by
  rcases ha.eq_or_lt with rfl | ha
  · simp [realShape_zero hμ]
  have ht := realShape_ge_smul hμ (dilate_nonneg hz ha.le) (inv_pos.mpr ha)
  rw [inv_smul_smul₀ ha.ne', inv_mul_le_iff₀ ha] at ht
  exact le_antisymm ht (realShape_ge_smul hμ hz ha)

theorem realShape_concave (hμ : ConditionB μ) : ConcaveOn ℝ (Ici 0) (realShape μ) := by
  refine ⟨convex_Ici _, fun z hz w hw a b ha hb _ => ?_⟩
  have hd := realShape_add hμ (dilate_nonneg hz ha) (dilate_nonneg hw hb)
  rwa [realShape_smul hμ a ha z hz, realShape_smul hμ b hb w hw] at hd

private theorem floor_mul_int (n : ℕ) {x : ℤ} (hx : 0 ≤ x) :
    (⌊(n : ℝ) * x⌋₊ : ℤ) = n * x := by
  lift x to ℕ using hx
  simp only [Int.cast_natCast, ← Nat.cast_mul, Nat.floor_natCast]

theorem realShape_lattice (hμ : ConditionB μ) (u : Site) (hu : 0 ≤ u) :
    realShape μ (u.1, u.2) = g μ hu := by
  have hz : (0 : ℝ × ℝ) ≤ ((u.1 : ℝ), (u.2 : ℝ)) :=
    ⟨Int.cast_nonneg hu.1, Int.cast_nonneg hu.2⟩
  have he (n : ℕ) : latticeFloor ((n : ℝ) • ((u.1,u.2) : ℝ × ℝ)) = n • u :=
    Prod.ext (floor_mul_int n hu.1) (floor_mul_int n hu.2)
  apply tendsto_nhds_unique (realShape_tendsto hμ hz)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ne_atTop (0 : ℕ)] with n hn
  simp only [lowerShape, he]
  change g μ hu = g μ (nsmul_nonneg hu n) / n
  rw [shape_nsmul hμ, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hn)]

end LPP.Shape
