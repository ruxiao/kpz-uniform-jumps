module

public import LPP.Shape.Strict
public import LPP.Shape.Support
public import LPP.Landscape.Scales
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The two parametrizations of supporting planes

Proved under (B), pp. 30–31. The price interchanges the horizontal and
vertical coefficients of a supporting plane. The label is the horizontal
coefficient, while the slope on the unit simplex is the difference of the
two coefficients. These parameters give an order isomorphism between the
open half-line above the mean and the real line.
-/

@[expose] public section

open MeasureTheory Set LPP.Landscape

noncomputable section

namespace LPP.Shape

variable (μ : Measure ℝ) [IsProbabilityMeasure μ]

/-- Slope on the unit simplex for the plane with horizontal coefficient `p`. -/
def slope (p : ℝ) : ℝ := p - price μ p

/-- Horizontal coefficient of the supporting plane with slope `d`. -/
def label (d : ℝ) : ℝ := d + intercept (simplex μ) d

variable {μ} (hμ : ConditionB μ) {p q d : ℝ}

include hμ

theorem mean_lt_price (hp : (∫ t, t ∂μ) < p) : (∫ t, t ∂μ) < price μ p :=
  (strict_plane hμ (price_supports hμ hp)).2

/-- A majorant with equality away from the horizontal axis determines the price. -/
theorem price_eq_of_touch
    (hs : ∀ z : ℝ × ℝ, 0 ≤ z → realShape μ z ≤ p * z.1 + q * z.2)
    {z : ℝ × ℝ} (hz : 0 ≤ z) (hy : 0 < z.2)
    (he : realShape μ z = p * z.1 + q * z.2) : price μ p = q := by
  have hp := (strict_plane hμ hs).1
  refine le_antisymm ?_ ?_
  · obtain ⟨x, hx, heq⟩ := (price_max hμ hp).1
    rw [← heq]
    have h := hs (x, 1) ⟨hx, zero_le_one⟩
    simp only [mul_one] at h
    exact sub_le_iff_le_add'.mpr h
  · have h := price_supports hμ hp z hz
    rw [he, add_le_add_iff_left] at h
    exact le_of_mul_le_mul_right h hy

/-- Exchanging the axes gives the price involution. -/
theorem price_price (hp : (∫ t, t ∂μ) < p) : price μ (price μ p) = p := by
  obtain ⟨x, hx⟩ := contacts_nonempty hμ hp
  have hpos : 0 < x := by
    refine lt_of_le_of_ne hx.1 ?_
    rintro rfl
    have he := price_at_contact hx
    rw [mul_zero, sub_zero, crossSection_zero hμ] at he
    exact (mean_lt_price hμ hp).ne' he
  have hs (z : ℝ × ℝ) (hz : 0 ≤ z) :
      realShape μ z ≤ price μ p * z.1 + p * z.2 := by
    rw [realShape_transpose hμ hz, add_comm]
    exact price_supports hμ hp z.swap ⟨hz.2, hz.1⟩
  apply price_eq_of_touch hμ hs (z := (1, x)) ⟨zero_le_one, hx.1⟩ hpos
  rw [realShape_transpose hμ ⟨zero_le_one, hx.1⟩, price_at_contact hx]
  simp [crossSection]

theorem intercept_max (d : ℝ) :
    IsGreatest ((fun u ↦ simplex μ u - d * u) '' Icc 0 1) (intercept (simplex μ) d) := by
  have hc : ContinuousOn (fun u ↦ simplex μ u - d * u) (Icc 0 1) :=
    (continuousOn_simplex hμ).sub (continuousOn_const.mul continuousOn_id)
  obtain ⟨v, hv, h⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hc
  have hg : IsGreatest ((fun u ↦ simplex μ u - d * u) '' Icc 0 1)
      (simplex μ v - d * v) := by
    refine ⟨⟨v, hv, rfl⟩, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    exact isMaxOn_iff.mp h u hu
  rwa [intercept, hg.csSup_eq]

theorem intercept_supports (d : ℝ) (z : ℝ × ℝ) (hz : 0 ≤ z) :
    realShape μ z ≤ label μ d * z.1 + intercept (simplex μ) d * z.2 := by
  rcases z with ⟨x, y⟩
  have hx : 0 ≤ x := hz.1
  have hy : 0 ≤ y := hz.2
  have ht := add_nonneg hx hy
  rcases ht.eq_or_lt with ht | ht
  · have hx' : x = 0 := by linarith
    have hy' : y = 0 := by linarith
    subst x y
    change realShape μ 0 ≤ label μ d * 0 + intercept (simplex μ) d * 0
    simp [realShape_zero hμ]
  let v := x / (x + y)
  have hv : v ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hx ht.le, (div_le_one ht).mpr (le_add_of_nonneg_right hy)⟩
  have hvx : (x + y) * v = x := mul_div_cancel₀ _ ht.ne'
  have he := realShape_smul hμ (x + y) ht.le (v, 1 - v) ⟨hv.1, sub_nonneg.mpr hv.2⟩
  rw [show (x + y) • ((v, 1 - v) : ℝ × ℝ) = (x, y) by
    simp [Prod.smul_mk, hvx, mul_sub]] at he
  have hb : simplex μ v - d * v ≤ intercept (simplex μ) d :=
    (intercept_max hμ d).2 ⟨v, hv, rfl⟩
  have h := mul_le_mul_of_nonneg_left hb ht.le
  rw [mul_sub, mul_left_comm _ d, hvx] at h
  change realShape μ (x, y) ≤ label μ d * x + intercept (simplex μ) d * y
  rw [he, label]
  unfold simplex at h ⊢
  linarith only [h]

theorem mean_lt_label (d : ℝ) : (∫ t, t ∂μ) < label μ d :=
  (strict_plane hμ (intercept_supports hμ d)).1

theorem mean_lt_intercept (d : ℝ) : (∫ t, t ∂μ) < intercept (simplex μ) d :=
  (strict_plane hμ (intercept_supports hμ d)).2

theorem price_label (d : ℝ) : price μ (label μ d) = intercept (simplex μ) d := by
  obtain ⟨v, hv, he⟩ := (intercept_max hμ d).1
  change simplex μ v - d * v = _ at he
  have hlt : v < 1 := by
    refine lt_of_le_of_ne hv.2 ?_
    rintro rfl
    have h := mean_lt_label hμ d
    rw [label, ← he, simplex, sub_self, realShape_unit hμ] at h
    linarith
  apply price_eq_of_touch hμ (intercept_supports hμ d) (z := (v, 1 - v))
    ⟨hv.1, sub_nonneg.mpr hv.2⟩ (sub_pos.mpr hlt)
  change simplex μ v = label μ d * v + intercept (simplex μ) d * (1 - v)
  rw [label, ← he]
  ring

theorem slope_label (d : ℝ) : slope μ (label μ d) = d := by
  rw [slope, price_label hμ, label, add_sub_cancel_right]

theorem strictMonoOn_slope : StrictMonoOn (slope μ) (Ioi (∫ x, x ∂μ)) := by
  intro x hx y hy hxy
  unfold slope
  linarith only [hxy, price_antitone hμ hx hy hxy.le]

theorem label_slope (hp : (∫ t, t ∂μ) < p) : label μ (slope μ p) = p :=
  (strictMonoOn_slope hμ).injOn (mean_lt_label hμ _) hp (slope_label hμ _)

theorem intercept_slope (hp : (∫ t, t ∂μ) < p) :
    intercept (simplex μ) (slope μ p) = price μ p := by
  rw [← price_label hμ, label_slope hμ hp]

theorem strictMono_label : StrictMono (label μ) := by
  intro d e h
  apply ((strictMonoOn_slope hμ).lt_iff_lt (mean_lt_label hμ d) (mean_lt_label hμ e)).mp
  rwa [slope_label hμ, slope_label hμ]

/-- The slope and label correspondences are mutual inverses and preserve order. -/
def slopeOrderIso : Ioi (∫ t, t ∂μ) ≃o ℝ where
  toFun p := slope μ p
  invFun d := ⟨label μ d, mean_lt_label hμ d⟩
  left_inv p := Subtype.ext (label_slope hμ p.2)
  right_inv d := slope_label hμ d
  map_rel_iff' := (strictMonoOn_slope hμ).le_iff_le (Subtype.property _) (Subtype.property _)

theorem continuousOn_slope : ContinuousOn (slope μ) (Ioi (∫ t, t ∂μ)) :=
  continuousOn_iff_continuous_domRestrict.mpr (slopeOrderIso hμ).continuous

private theorem intercept_diff_le (d e : ℝ) :
    intercept (simplex μ) d - intercept (simplex μ) e ≤ |d - e| := by
  obtain ⟨v, hv, he⟩ := (intercept_max hμ d).1
  have h : simplex μ v - e * v ≤ intercept (simplex μ) e :=
    (intercept_max hμ e).2 ⟨v, hv, rfl⟩
  have h₁ : (e - d) * v ≤ |d - e| := by
    rw [abs_sub_comm]
    exact (mul_le_mul_of_nonneg_right (le_abs_self _) hv.1).trans
      (mul_le_of_le_one_right (abs_nonneg _) hv.2)
  rw [← he]
  linarith only [h, h₁]

theorem lipschitzWith_intercept : LipschitzWith 1 (intercept (simplex μ)) := by
  refine LipschitzWith.of_dist_le_mul fun d e ↦ ?_
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul, abs_le]
  refine ⟨?_, intercept_diff_le hμ d e⟩
  rw [abs_sub_comm]
  linarith only [intercept_diff_le hμ e d]

theorem continuous_intercept : Continuous (intercept (simplex μ)) :=
  (lipschitzWith_intercept hμ).continuous

theorem continuous_label : Continuous (label μ) := continuous_id.add (continuous_intercept hμ)

theorem compact_label_image {s : Set ℝ} (hs : IsCompact s) :
    IsCompact (label μ '' s) ∧ label μ '' s ⊆ Ioi (∫ t, t ∂μ) := by
  refine ⟨hs.image (continuous_label hμ), ?_⟩
  rintro _ ⟨d, _, rfl⟩
  exact mean_lt_label hμ d

theorem compact_slope_image {s : Set ℝ} (hs : IsCompact s) (hp : s ⊆ Ioi (∫ t, t ∂μ)) :
    IsCompact (slope μ '' s) :=
  hs.image_of_continuousOn ((continuousOn_slope hμ).mono hp)

theorem label_image_Icc (a b : ℝ) : label μ '' Icc a b = Icc (label μ a) (label μ b) :=
  (continuous_label hμ).image_Icc_of_strictMono (strictMono_label hμ)

theorem slope_image_Icc (hp : (∫ t, t ∂μ) < p) (hq : (∫ t, t ∂μ) < q) :
    slope μ '' Icc p q = Icc (slope μ p) (slope μ q) := by
  have h := label_image_Icc hμ (slope μ p) (slope μ q)
  rw [label_slope hμ hp, label_slope hμ hq] at h
  rw [← h, image_image]
  simp [slope_label hμ]

end LPP.Shape
