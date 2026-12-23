module

public import LPP.Directional.RegularBasic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Half-Hölder bound for all supporting slopes, p. 50

Test (4.2) at a level proportional to the cube of the gap between the
supporting slopes. The compact bound on the slopes makes a single choice
of proportionality valid throughout the interval, including coincident
abscissae.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace LPP.Shape

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p q x y a b s : ℝ}

/-- The uniform sublevel estimate (4.2). -/
def SublevelLower (μ : Measure ℝ) [IsProbabilityMeasure μ] : Prop :=
  ∀ {p₀ p₁ : ℝ}, (∫ t, t ∂μ) < p₀ → p₀ ≤ p₁ →
    ∃ c s₀ : ℝ, 0 < c ∧ 0 < s₀ ∧ ∀ p ∈ Icc p₀ p₁, ∀ s ∈ Ioc 0 s₀,
      c * s ^ (2 / 3 : ℝ) ≤ sublevelLength μ p s

/-- At the average slope the deficit sublevel can extend by at most
`2s/(p-q)` past either abscissa if `p > q`. We keep the estimate undivided. -/
theorem sublevelLength_between (hμ : ConditionB μ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxp : SupportsCross μ x p) (hyq : SupportsCross μ y q) (hs : 0 ≤ s) :
    (p - q) * sublevelLength μ ((p + q) / 2) s ≤ (p - q) * (y - x) + 4 * s := by
  have hp : (∫ t, t ∂μ) < (p + q) / 2 := by
    linarith only [hxp.mean_lt hμ, hyq.mean_lt hμ]
  obtain ⟨l, r, hlr, he, hlen⟩ := deficitSublevel_interval hμ hp hs
  have hl : l ∈ deficitSublevel μ ((p + q) / 2) s := he.symm ▸ left_mem_Icc.mpr hlr
  have hr : r ∈ deficitSublevel μ ((p + q) / 2) s := he.symm ▸ right_mem_Icc.mpr hlr
  have hL := hl.2
  have hR := hr.2
  have hX := deficit_nonneg hμ hp hx
  have hY := deficit_nonneg hμ hp hy
  unfold deficit at hL hR hX hY
  rw [hlen]
  linarith only [hL, hR, hX, hY, hxp l hl.1, hyq r hr.1]


private theorem slope_gap_bound {u c d s₀ : ℝ} (hd : 0 < d) (hdc : 8 * d ≤ c)
    (hu : d * u ≤ min s₀ 1)
    (h : 0 < u → ∀ s ∈ Ioc 0 s₀, u * (c * s ^ (2 / 3 : ℝ)) ≤ u * (y - x) + 4 * s) :
    u ≤ (√(4 * d ^ 3))⁻¹ * √|x - y| := by
  rcases le_or_gt u 0 with hn | hn
  · exact hn.trans (by positivity)
  have ht := mul_pos hd hn
  have hs : (d * u) ^ 3 ∈ Ioc (0 : ℝ) s₀ :=
    ⟨pow_pos ht _, (pow_le_of_le_one ht.le (hu.trans (min_le_right _ _)) (by decide)).trans
      (hu.trans (min_le_left _ _))⟩
  have hℓ := h hn _ hs
  rw [← Real.rpow_natCast_mul ht.le, show ((3 : ℕ) : ℝ) * (2 / 3) = 2 by norm_num,
    Real.rpow_two] at hℓ
  have hgap : 4 * d ^ 3 * u ^ 2 ≤ y - x := by
    apply le_of_mul_le_mul_left _ hn
    linarith only [hℓ, mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hdc (sq_nonneg (d * u))) hn.le]
  have hh := Real.sqrt_le_sqrt (hgap.trans (le_abs_self _))
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hn.le, abs_sub_comm] at hh
  rwa [le_inv_mul_iff₀ (by positivity)]

/-- All supporting slopes are uniformly half-Hölder on a compact subinterval
of `(0,∞)`. In particular this bound also compares slopes at the same point. -/
theorem supportsCross_holder (hμ : ConditionB μ) (hsub : SublevelLower μ)
    (ha : 0 < a) (hab : a ≤ b) :
    ∃ K : ℝ, 0 < K ∧ ∀ {x y p q : ℝ}, x ∈ Icc a b → y ∈ Icc a b →
      SupportsCross μ x p → SupportsCross μ y q → |p - q| ≤ K * √|x - y| := by
  obtain ⟨p₀, p₁, hp₀, hI, hrange⟩ := compact_support_range hμ ha hab
  obtain ⟨c, s₀, hc, hs₀, hℓ⟩ := hsub hp₀ hI
  have hM : 0 < p₁ - p₀ + 1 := by linarith only [hI]
  let d := min (c / 8) (min s₀ 1 / (p₁ - p₀ + 1))
  have hd : 0 < d := by unfold d; positivity
  have hdc : 8 * d ≤ c := by
    have h : d ≤ c / 8 := min_le_left _ _
    linarith only [h]
  have hdM : d * (p₁ - p₀ + 1) ≤ min s₀ 1 := (le_div_iff₀ hM).mp (min_le_right _ _)
  have hbound {x y p q : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b)
      (hp : SupportsCross μ x p) (hq : SupportsCross μ y q) :
      p - q ≤ (√(4 * d ^ 3))⁻¹ * √|x - y| := by
    have hp' := hrange hx hp
    have hq' := hrange hy hq
    have hm : (p + q) / 2 ∈ Icc p₀ p₁ := by
      constructor <;> linarith only [hp'.1, hp'.2, hq'.1, hq'.2]
    refine slope_gap_bound hd hdc ((mul_le_mul_of_nonneg_left
      (show p - q ≤ p₁ - p₀ + 1 by linarith only [hp'.2, hq'.1]) hd.le).trans hdM) ?_
    intro hgap s hs
    exact (mul_le_mul_of_nonneg_left (hℓ _ hm s hs) hgap.le).trans
      (sublevelLength_between hμ (ha.le.trans hx.1) (ha.le.trans hy.1) hp hq hs.1.le)
  refine ⟨(√(4 * d ^ 3))⁻¹, by positivity, ?_⟩
  intro x y p q hx hy hp hq
  rw [abs_le]
  have h := hbound hy hx hq hp
  rw [abs_sub_comm y] at h
  exact ⟨by linarith only [h], hbound hx hy hp hq⟩

end LPP.Shape
