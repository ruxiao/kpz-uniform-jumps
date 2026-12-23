module

public import LPP.Directional.Maximal
public import LPP.Directional.EntranceBasic
public import LPP.Stationary.Existence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The horizontal estimate of (4.3), p. 48

Stationarity turns a moment bound at the origin into a bound at every
integer base point. The horizontal estimate uses (3.2) for the actual law
of Lemma 3.1 and a common upper label.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace LPP.Directional
open Stationary

variable {ν : ProbabilityMeasure State} {p q r C P : ℝ} {u : Site}

/-- The two-sided maximum of centered increments from `x` parallel to `u`. -/
def centeredMax (p q : ℝ) (x u : Site) (k : ℕ) (s : State) : ℝ :=
  ⨆ i : Icc (-(k : ℤ)) (k : ℤ), |centered p q x (x + i.val • u) s|

theorem measurable_centeredMax (p q : ℝ) (x u : Site) (k : ℕ) :
    Measurable (centeredMax p q x u k) := by
  unfold centeredMax
  refine Measurable.iSup fun i => ?_
  exact continuous_abs.measurable.comp (measurable_centered p q _ _)

theorem centeredMax_nonneg (p q : ℝ) (x u : Site) (k : ℕ) (s : State) :
    0 ≤ centeredMax p q x u k s := Real.iSup_nonneg fun _ => abs_nonneg _

theorem le_centeredMax (p q : ℝ) (x u : Site) {k : ℕ} {i : ℤ} (hi : |i| ≤ (k : ℤ))
    (s : State) : |centered p q x (x + i • u) s| ≤ centeredMax p q x u k s := by
  have : Finite (Icc (-(k : ℤ)) (k : ℤ)) := (finite_Icc _ _).to_subtype
  exact le_ciSup (Finite.bddAbove_range
    (fun j : Icc (-(k : ℤ)) (k : ℤ) => |centered p q x (x + j.val • u) s|))
      ⟨i, abs_le.mp hi⟩

/-- Stationary form of the maximal moment bound. The hypothesis concerns
only positive displacements in a single direction from zero. -/
theorem centeredMax_bound (hs : ∀ z, ν.map (shift z) = ν) (hC : 0 ≤ C)
    (h : ∀ r : ℝ, 1 ≤ r → ∀ n : ℕ, 0 < n →
      eLpNorm (centered p q 0 (n • u)) (ENNReal.ofReal r) (ν : Measure State) ≤
        ENNReal.ofReal (C * r * Real.sqrt n))
    (x : Site) (hr : 1 ≤ r) (k : ℕ) :
    eLpNorm (centeredMax p q x u k) (ENNReal.ofReal r) (ν : Measure State) ≤
      ENNReal.ofReal (128 * C * r * Real.sqrt k) := by
  let X (i : ℤ) := centered p q x (x + i • u)
  have he : centeredMax p q x u k = maximal X k := by
    funext s
    simp only [maximal, intervalMax, centeredMax, X, zero_smul, add_zero, centered_self, sub_zero]
  rw [he]
  refine maximal_moment hC ?_ hr k
  intro t ht i n hn
  have hm : MeasurePreserving (shift (x + i • u)) (ν : Measure State) (ν : Measure State) :=
    ⟨(continuous_shift _).measurable, congrArg ProbabilityMeasure.toMeasure (hs _)⟩
  have he' : X (i + n) - X i = centered p q 0 (n • u) ∘ shift (x + i • u) := by
    funext s
    simp only [X, Pi.sub_apply, Function.comp_apply, centered_shift, zero_add]
    rw [show n • u + (x + i • u) = x + (i + (n : ℤ)) • u by
      rw [add_smul, natCast_zsmul]; ac_rfl]
    linarith only [centered_add p q s x (x + i • u) (x + (i + (n : ℤ)) • u)]
  rw [he', eLpNorm_comp_measurePreserving (measurable_centered ..).aestronglyMeasurable hm]
  exact h t ht n hn

/-- The input factor to (4.3), linear in the common bound `P` on `p+1`. -/
def horizontalFactor (P : ℝ) := 2 * P * (2 * Real.exp (1 / 2))

theorem horizontalFactor_nonneg (hP : 0 ≤ P) : 0 ≤ horizontalFactor P := by
  unfold horizontalFactor
  positivity

theorem horizontalConstant_le (hP : 0 ≤ P) (hr : 1 ≤ r) :
    horizontalConstant P r ≤ horizontalFactor P * r := by
  have hr' := zero_lt_one.trans_le hr
  have ht : 1 ≤ 2 * Real.exp (1 / 2) := by linarith [Real.add_one_le_exp (1 / 2)]
  have he : (2 * Real.exp (1 / 2)) ^ r⁻¹ ≤ 2 * Real.exp (1 / 2) :=
    (Real.rpow_le_rpow_of_exponent_le ht (inv_le_one_of_one_le₀ hr)).trans_eq
      (Real.rpow_one _)
  unfold horizontalConstant horizontalFactor
  exact (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2 * r * P)).trans_eq (by ring)

/-- Horizontal case of (4.3) at an arbitrary base point. -/
theorem centeredMax_horizontal (hs : ∀ z, ν.map (shift z) = ν)
    (hh : HorizontalMoments ν p (horizontalConstant P)) (hP : 0 ≤ P)
    (q : ℝ) (x : Site) (hr : 1 ≤ r) (k : ℕ) :
    eLpNorm (centeredMax p q x (1, 0) k) (ENNReal.ofReal r) (ν : Measure State) ≤
      ENNReal.ofReal (128 * horizontalFactor P * r * Real.sqrt k) := by
  refine centeredMax_bound hs (horizontalFactor_nonneg hP) ?_ x hr k
  intro t ht n hn
  have he : centered p q 0 (n • (1, 0)) =
      (fun s => increment s 0 (n • (1, 0)) - n * p) := by
    funext s
    simp [centered, mul_comm p]
  rw [he]
  exact (hh t ht n hn).trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (horizontalConstant_le hP ht) (Real.sqrt_nonneg n)))

theorem boundaryScore_le_centeredMax (p q : ℝ) (m j : ℤ) {y : ℤ} {k : ℕ}
    (hy : |y - j| ≤ (k : ℤ)) (s : State) :
    |boundaryScore p q m j y s| ≤ centeredMax p q (j, m) (1, 0) k s := by
  rw [boundaryScore, centered_swap, abs_neg]
  simpa [Prod.mk_add_mk] using le_centeredMax p q (j, m) (1, 0) hy s

/-- The same law furnished by Lemma 3.1 satisfies the maximal estimate
with a constant uniform over all admissible labels below `p₁`. -/
theorem stationary_maximal_horizontal {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : ConditionB μ) (hp : (∫ t, t ∂μ) < p) {p₁ : ℝ} (hp₁ : p ≤ p₁) :
    ∃ ν : ProbabilityMeasure State, RecoveringLaw (iidLaw μ) ν ∧
      HorizontalMoments ν p (horizontalConstant (p + 1)) ∧
      (∀ v, Integrable (fromZero v) (ν : Measure State)) ∧
      ∀ (x : Site) (r : ℝ), 1 ≤ r → ∀ k : ℕ,
        eLpNorm (centeredMax p (Shape.price μ p) x (1, 0) k) (ENNReal.ofReal r)
          (ν : Measure State) ≤
          ENNReal.ofReal (128 * horizontalFactor (p₁ + 1) * r * Real.sqrt k) := by
  obtain ⟨ν, hν, hh, hi, _⟩ := stationary_increments hμ hp
  refine ⟨ν, hν, hh, hi, ?_⟩
  intro x r hr k
  have hP : 0 ≤ p + 1 := by linarith [LowerTail.label_pos hμ hp]
  refine (centeredMax_horizontal hν.stationary hh hP _ x hr k).trans (ENNReal.ofReal_le_ofReal ?_)
  have ht : horizontalFactor (p + 1) ≤ horizontalFactor (p₁ + 1) := by
    unfold horizontalFactor
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hr' := zero_lt_one.trans_le hr
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ht (by norm_num)) hr'.le) (Real.sqrt_nonneg k)

end LPP.Directional
