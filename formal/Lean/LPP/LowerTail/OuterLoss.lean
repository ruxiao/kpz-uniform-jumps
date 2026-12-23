module

public import LPP.LowerTail.OuterBand
public import LPP.LowerTail.ShortK
import Mathlib.Tactic.Linarith

/-!
# Expected loss after concatenating full and partial slabs, p. 44

The integer displacement from the short-height estimate can be zero.
At zero remaining height there is no extra score. For positive remaining
height, subadditivity of the cost suffices in either order of the slabs.
-/

@[expose] public section
noncomputable section
open MeasureTheory

namespace LPP.LowerTail
open Shape

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {m r : ℤ} {p p₁ A : ℝ} {K j : ℕ}
  {x y : Site}

/-- Slope determined by the first minimizing displacement at height m. -/
def outerSlope (μ : Measure ℝ) [IsProbabilityMeasure μ] (p : ℝ) (hm : 0 < m) : ℝ :=
  (firstMin μ p hm : ℝ) / m

/-- The remainder displacement in either outer connection. -/
def outerShort (μ : Measure ℝ) [IsProbabilityMeasure μ] (p : ℝ) (hm : 0 < m) (r : ℤ) : ℕ :=
  displacementTwice (shortK μ p hm) m r

@[simp] theorem outerShort_zero (μ : Measure ℝ) [IsProbabilityMeasure μ] (p : ℝ) (hm : 0 < m) :
    outerShort μ p hm 0 = 0 := by
  rw [outerShort, displacementTwice_of_le _ hm.le, shortK_zero]

def outerLossBound (μ : Measure ℝ) [IsProbabilityMeasure μ] (p₁ : ℝ) (K : ℕ) : ℝ :=
  K * (6 + p₁ / weightSpread μ) + shortCost + 33

variable (hμ : ConditionB μ)
include hμ

theorem outerLossBound_pos (hp₁ : 0 ≤ p₁) (K : ℕ) : 0 < outerLossBound μ p₁ K := by
  have hδ := weightSpread_pos hμ
  have hs := shortCost_nonneg
  unfold outerLossBound
  positivity

theorem integrable_rowValue (p q : ℝ) (h : x ≤ y) :
    Integrable (fun ω ↦ rowValue ω p q h) (iid μ) :=
  (((hμ.integrable_passage _).add (hμ.integrable_weight _)).sub
    (integrable_const _)).sub (integrable_const _)

theorem integrable_rowValue_loss (p q : ℝ) (h : x ≤ y) :
    Integrable (fun ω ↦ (rowValue ω p q h)⁻) (iid μ) :=
  (integrable_rowValue hμ p q h).neg.sup (integrable_const _)

theorem rowValue_loss_translate (p q : ℝ) (hm : 0 < m) (h : x ≤ y)
    (hy : y.2 = x.2 + m - 1) {i : ℕ} (hi : y.1 - x.1 = (i : ℤ)) :
    (∫ ω, (rowValue ω p q h)⁻ ∂iid μ) =
      ∫ ω, (endpointValue ω p q hm (Int.natCast_nonneg i))⁻ ∂iid μ := by
  let f := fun ω ↦ (endpointValue ω p q hm (Int.natCast_nonneg i))⁻
  have hf : Integrable f (iid μ) :=
    (integrable_endpoint hμ p q hm (Int.natCast_nonneg i)).neg.sup (integrable_const _)
  have ht := iid_translate μ x
  have he := integral_map (μ := iid μ) (f := f) ht.measurable.aemeasurable
    (by rw [ht.map_eq]; exact hf.aestronglyMeasurable)
  rw [ht.map_eq] at he
  refine Eq.trans ?_ he.symm
  apply integral_congr_ae
  filter_upwards with ω
  rw [rowValue_translate ω p q hm h hy]
  simp only [hi, f]

variable (hp : (∫ x, x ∂μ) < p) {hm : 0 < m} (hA : costScale μ p hm ≤ A)
include hp hA

theorem outerShort_bound (hr : 0 ≤ r) (hrm : r ≤ 2 * m) :
    |(outerShort μ p hm r : ℝ) - outerSlope μ p hm * r| ≤
      (10 * shortCost + 4) * widthAt μ p hm A := by
  have hC : 0 ≤ 10 * shortCost + 4 := by linarith only [shortCost_nonneg]
  rcases hr.eq_or_lt with rfl | hr
  · simpa using mul_nonneg hC (Nat.cast_nonneg (α := ℝ) (widthAt μ p hm A))
  exact (shortK_estimates hμ hp hm hr hrm).1.trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (widthAt_mono hμ hp hm hA)) hC)

theorem outerShort_cost (hr : 0 < r) (hrm : r ≤ 2 * m) :
    endpointCost μ p hr (outerShort μ p hm r) ≤ (shortCost + 1) * A := by
  have hh := displacementTwice_cost hμ hp hm (shortK_self μ p hm)
    (fun hi he ↦ shortK_cost hμ hp hm hi he) hr hrm
  rw [add_mul, one_mul]
  exact hh.trans (add_le_add (mul_le_mul_of_nonneg_left hA shortCost_nonneg) hA)

theorem endpoint_loss_outer (hp₁ : p ≤ p₁) (hK : 0 < K)
    (hr : 0 ≤ r) (hrm : r ≤ 2 * m)
    (hl : K * bandLeft μ p hm A ≤ j)
    (hu : j ≤ K * (bandLeft μ p hm A + widthAt μ p hm A)) :
    (∫ ω, (endpointValue ω p (price μ p)
      (add_pos_of_pos_of_nonneg (mul_pos (Int.natCast_pos.mpr hK) hm) hr)
      (Int.natCast_nonneg (j + outerShort μ p hm r)))⁻ ∂iid μ) ≤
    outerLossBound μ p₁ K * A := by
  have hM := mul_pos (Int.natCast_pos.mpr hK) hm
  have hfull := endpointCost_outer_slabs hμ hp hA hp₁ hK hl hu
  have hd : freeAbsMean μ p hM ≤ 2 * K * A :=
    (freeAbsMean_le_scale hμ hp hM).trans
      ((costScale_mul hμ hp hm hK).trans (mul_le_mul_of_nonneg_left hA (by positivity)))
  have hpos := (costScale_pos hμ hp hm).trans_le hA
  rw [outerLossBound]
  rcases hr.eq_or_lt with rfl | hr
  · simp only [outerShort_zero, add_zero]
    refine (endpoint_loss_le hμ hp hM j).trans ?_
    linarith only [hfull, hd, hpos, mul_nonneg shortCost_nonneg hpos.le,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) K) hpos.le]
  have hrest : freeAbsMean μ p hr ≤ 16 * A :=
    (freeAbsMean_short hμ hp hm hr (by omega)).trans
      (mul_le_mul_of_nonneg_left hA (by norm_num))
  have hc := (endpointCost_add hμ p hM hr j (outerShort μ p hm r)).trans
    (add_le_add hfull (outerShort_cost hμ hp hA hr hrm))
  refine (endpoint_loss_le hμ hp (add_pos hM hr) _).trans ?_
  linarith only [hc, freeAbsMean_add hμ hp hM hr, hd, hrest]

/-- Convert the split of the displacement into reachability and the
expected negative score of the actual piece in the translated slab. -/
theorem rowValue_loss_outer (hp₁ : p ≤ p₁) (hK : 0 < K)
    (hr : 0 ≤ r) (hrm : r ≤ 2 * m)
    (hy : y.2 = x.2 + (K * m + r) - 1)
    (hs : ∃ j : ℕ, y.1 - x.1 = (j : ℤ) + outerShort μ p hm r ∧
      K * bandLeft μ p hm A ≤ j ∧ j ≤ K * (bandLeft μ p hm A + widthAt μ p hm A)) :
    ∃ h : x ≤ y, (∫ ω, (rowValue ω p (price μ p) h)⁻ ∂iid μ) ≤
      outerLossBound μ p₁ K * A := by
  obtain ⟨j, hj, hl, hu⟩ := hs
  have hM := add_pos_of_pos_of_nonneg (mul_pos (Int.natCast_pos.mpr hK) hm) hr
  have h : x ≤ y := ⟨by omega, by omega⟩
  refine ⟨h, ?_⟩
  rw [rowValue_loss_translate hμ p _ hM h hy (i := j + outerShort μ p hm r)
    (by rw [Nat.cast_add, hj])]
  exact endpoint_loss_outer hμ hp hA hp₁ hK hr hrm hl hu

end LPP.LowerTail

