module

public import LPP.Tube.Length
public import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Compact ranges of supporting slopes of the shape, p. 50

The cross section is concave on the nonnegative half-line. Supporting slopes
exist at every positive abscissa and lie strictly above the one-site mean.
These statements do not use the lower estimate (4.2).
-/

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace LPP.Shape

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p q x y a b : ℝ}

/-- The affine function with slope `p` through the graph at `x` majorizes `G`. -/
def SupportsCross (μ : Measure ℝ) [IsProbabilityMeasure μ] (x p : ℝ) : Prop :=
  ∀ z : ℝ, 0 ≤ z → crossSection μ z ≤ crossSection μ x + p * (z - x)

theorem SupportsCross.antitone (hxp : SupportsCross μ x p) (hyq : SupportsCross μ y q)
    (hx : 0 ≤ x) (hy : x < y) : q ≤ p := by
  by_contra! hpq
  linarith only [hxp y (hx.trans hy.le), hyq x hx, mul_pos (sub_pos.mpr hpq) (sub_pos.mpr hy)]

theorem supportsCross_of_contact (hμ : ConditionB μ) (hp : (∫ t, t ∂μ) < p)
    (hx : x ∈ contacts μ p) : SupportsCross μ x p := by
  intro z hz
  have h := le_price hμ hp hz
  rw [price_at_contact hx] at h
  linarith only [h]

theorem SupportsCross.contact (hxp : SupportsCross μ x p) (hx : 0 ≤ x) : x ∈ contacts μ p := by
  have h : IsGreatest ((fun t => crossSection μ t - p * t) '' Ici 0)
      (crossSection μ x - p * x) := by
    refine ⟨⟨x, hx, rfl⟩, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    change crossSection μ z - p * z ≤ _
    linarith only [hxp z hz]
  refine ⟨hx, ?_⟩
  unfold deficit price
  rw [h.csSup_eq]
  ring

/-- The growth by a square root near the horizontal axis excludes the mean
as a possible supporting slope. -/
theorem SupportsCross.mean_lt (hxp : SupportsCross μ x p) (hμ : ConditionB μ) :
    (∫ t, t ∂μ) < p := by
  by_contra! hp
  obtain ⟨c, hc, h⟩ := shape_near_axis hμ
  obtain ⟨k, hk⟩ := exists_nat_gt ((crossSection μ x - p * x - (∫ t, t ∂μ)) / c)
  rw [div_lt_iff₀ hc] at hk
  have hg (n : ℕ) : ((n : ℝ) + 1) * (∫ t, t ∂μ) + c * √(n : ℝ) ≤
      crossSection μ x + p * ((n : ℝ) - x) := by
    refine le_trans ?_ (hxp n (Nat.cast_nonneg n))
    have he := realShape_lattice hμ ((n : ℤ), 1) (by simp [Prod.le_def])
    simpa only [crossSection, Int.cast_natCast, Int.cast_one] using (h n).trans_eq he.symm
  have hs := hg (k ^ 2)
  rw [Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg k)] at hs
  linarith only [hs, hk, mul_le_mul_of_nonneg_right hp (sq_nonneg (k : ℝ))]


/-- Both one-sided derivatives support the concave shape. -/
theorem exists_supporting_derivs (hμ : ConditionB μ) (hx : 0 < x) :
    ∃ l r : ℝ, SupportsCross μ x l ∧ SupportsCross μ x r ∧
      HasDerivWithinAt (crossSection μ) l (Iio x) x ∧
      HasDerivWithinAt (crossSection μ) r (Ioi x) x := by
  have h := (crossSection_concave hμ).neg
  have hi : x ∈ interior (Ici (0 : ℝ)) := by rw [interior_Ici]; exact hx
  have hlr := h.leftDeriv_le_rightDeriv_of_mem_interior hi
  have hs (t : ℝ) (hl : derivWithin (-crossSection μ) (Iio x) x ≤ t)
      (hr : t ≤ derivWithin (-crossSection μ) (Ioi x) x) : SupportsCross μ x (-t) := by
    intro z hz
    rcases lt_trichotomy z x with hzx | rfl | hxz
    · have hsec := (h.slope_le_leftDeriv_of_mem_interior hz hi hzx).trans hl
      rw [slope_def_field, Pi.neg_apply, Pi.neg_apply, div_le_iff₀ (sub_pos.mpr hzx)] at hsec
      linarith only [hsec]
    · simp
    · have hsec := hr.trans (h.rightDeriv_le_slope_of_mem_interior hi hz hxz)
      rw [slope_def_field, Pi.neg_apply, Pi.neg_apply, le_div_iff₀ (sub_pos.mpr hxz)] at hsec
      linarith only [hsec]
  refine ⟨_, _, hs _ le_rfl hlr, hs _ hlr le_rfl, ?_, ?_⟩
  · simpa only [neg_neg] using (h.hasDerivWithinAt_leftDeriv_of_mem_interior hi).neg
  · simpa only [neg_neg] using (h.hasDerivWithinAt_rightDeriv_of_mem_interior hi).neg

theorem exists_supportsCross (hμ : ConditionB μ) (hx : 0 < x) :
    ∃ p : ℝ, SupportsCross μ x p := by
  obtain ⟨p, _, hp, _⟩ := exists_supporting_derivs hμ hx
  exact ⟨p, hp⟩

/-- All supporting labels on a compact positive interval belong to a single
compact interval strictly above the mean. -/
theorem compact_support_range (hμ : ConditionB μ) (ha : 0 < a) (hab : a ≤ b) :
    ∃ p₀ p₁ : ℝ, (∫ t, t ∂μ) < p₀ ∧ p₀ ≤ p₁ ∧
      ∀ {x p : ℝ}, x ∈ Icc a b → SupportsCross μ x p → p ∈ Icc p₀ p₁ := by
  obtain ⟨p₀, h₀⟩ := exists_supportsCross hμ ((ha.trans_le hab).trans (lt_add_one b))
  obtain ⟨p₁, h₁⟩ := exists_supportsCross hμ (half_pos ha)
  have hh := half_lt_self ha
  refine ⟨p₀, p₁, h₀.mean_lt hμ, h₁.antitone h₀ (half_pos ha).le
    ((hh.trans_le hab).trans (lt_add_one b)), ?_⟩
  intro x p hx hp
  exact ⟨hp.antitone h₀ (ha.le.trans hx.1) (hx.2.trans_lt (lt_add_one b)),
    h₁.antitone hp (half_pos ha).le (hh.trans_le hx.1)⟩

end LPP.Shape
