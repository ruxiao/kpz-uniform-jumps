module

public import LPP.Directional.TranslateMean
public import LPP.Directional.RecoverDistanceMoment
public import LPP.Directional.MinCost
public import LPP.LowerTail.ScaleBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Proposition 4.1, scale bounds (4.1), pp. 48–50

For fixed ε, choose the separation as an integer multiple of the width.
Integrating the two-start estimate yields a uniform quantitative bound
on the absolute mean of the free optimum. This lets us absorb ε A directly.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace LPP.Directional
open LowerTail Shape Stationary

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p₀ p₁ : ℝ}

/-- The first-moment estimate from the comparison of two translated starts.
The constant B is uniform in the label and height for any ε > 0. -/
theorem free_mean_bound (hμ : ConditionB μ) (hp₀ : (∫ x, x ∂μ) < p₀)
    (hI : p₀ ≤ p₁) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ p ∈ Icc p₀ p₁, ∀ {m : ℤ} (hm : 0 < m),
      Real.sqrt (width μ p hm) ≤ costScale μ p hm →
      freeAbsMean μ p hm ≤ B * Real.sqrt (width μ p hm) + ε * costScale μ p hm := by
  obtain ⟨L,_,hs⟩ := separated_mean hμ hp₀ hI hε
  obtain ⟨C,hC,hb⟩ := uniform_optScore_entryScore hμ hp₀ hI
  let n := ⌈L⌉₊
  have hn : L ≤ (n : ℝ) := Nat.le_ceil L
  have hh₁ := horizontalFactor_nonneg (show 0 ≤ p₁+1 by linarith [label_pos hμ (hp₀.trans_le hI)])
  refine ⟨137*C + 34816*horizontalFactor (p₁+1)*Real.sqrt n, by positivity, ?_⟩
  intro p hp m hm ha
  have hp' := hp₀.trans_le hp.1
  obtain ⟨ν,hν,hh,hi,he,hae⟩ := stationary_entrances hμ hp'
  have herr := hb p hp hν hh hm ha (hae.mono fun _ h => h m hm 0)
  let w := width μ p hm
  have hsep : L * (width μ p hm : ℝ) ≤ ((↑(n*w) : ℤ) : ℝ) := by
    rw [Int.cast_natCast, Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg _)
  have h1 := hs hν p hp hm hsep
  have h2 := translated_mean hμ hp' hp.2 hν hh hi hm (firstMin μ p hm) (n*w)
  have h3 := abs_integral_optScore_le hμ hp' hν hi he hm (firstMin μ p hm)
  rw [Nat.cast_mul (α := ℝ), Real.sqrt_mul (Nat.cast_nonneg _)] at h2
  unfold w at h1 h2
  linarith only [h1, h2, (neg_le_abs _).trans h3, herr]

/-- The upper bound in (4.1). -/
theorem cost_upper (hμ : ConditionB μ) (hp₀ : (∫ x, x ∂μ) < p₀)
    (hI : p₀ ≤ p₁) :
    ∃ C : ℝ, 0 < C ∧ ∀ p ∈ Icc p₀ p₁, ∀ {m : ℤ} (hm : 0 < m),
      costScale μ p hm ≤ C * Real.sqrt (width μ p hm) := by
  obtain ⟨K,hK,hk⟩ := costScale_le_freeAbsMean_add_sqrt_width hμ hp₀ hI
  obtain ⟨B,hB,hb⟩ := free_mean_bound hμ hp₀ hI (by positivity : 0 < 1 / (2*K))
  refine ⟨max 1 (2*K*(B+1)), zero_lt_one.trans_le (le_max_left ..), ?_⟩
  intro p hp m hm
  have hw := Real.sqrt_nonneg (width μ p hm : ℝ)
  rcases le_total (costScale μ p hm) (Real.sqrt (width μ p hm)) with ha | ha
  · exact ha.trans (le_mul_of_one_le_left hw (le_max_left ..))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right ..) hw)
  have h := mul_le_mul_of_nonneg_left (hb p hp hm ha) hK.le
  have he : K * (1 / (2*K) * costScale μ p hm) = costScale μ p hm / 2 := by field_simp
  linarith only [h, he, hk p hp hm]

/-- Both conclusions of (4.1) with a single pair of constants. -/
theorem scale_estimates (hμ : ConditionB μ) (hp₀ : (∫ x, x ∂μ) < p₀)
    (hI : p₀ ≤ p₁) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ p ∈ Icc p₀ p₁, ∀ {m : ℤ} (hm : 0 < m),
      costScale μ p hm ≤ C * Real.sqrt (width μ p hm) ∧
      c * Real.sqrt m ≤ (width μ p hm : ℝ) := by
  obtain ⟨C,hC,hu⟩ := cost_upper hμ hp₀ hI
  obtain ⟨c,_,hc,_,hl⟩ := scale_bounds hμ hp₀ hI
  refine ⟨Real.sqrt c / C,C,by positivity,hC,?_⟩
  intro p hp m hm
  refine ⟨hu p hp hm,?_⟩
  have hp' := hp₀.trans_le hp.1
  have hd := (freeAbsMean_le_scale hμ hp' hm).trans (hu p hp hm)
  have ha := (hl p hp hm hm le_rfl).2.2.2.2
  have hw := Nat.cast_nonneg (α := ℝ) (width μ p hm)
  have hb := ha.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (freeAbsMean_pos hμ hp' hm).le hd 2) hw)
  rw [mul_pow, Real.sq_sqrt hw, mul_assoc, ← sq, ← mul_pow] at hb
  rw [div_mul_eq_mul_div, div_le_iff₀ hC, mul_comm _ C, ← Real.sqrt_mul hc.le]
  exact Real.sqrt_le_iff.mpr ⟨by positivity,hb⟩

end LPP.Directional
