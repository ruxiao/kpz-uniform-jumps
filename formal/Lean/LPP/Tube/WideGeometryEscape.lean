module

public import LPP.Tube.WideGeometry
public import LPP.LowerTail.Escape
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Probability of a crossing between the outer columns, p. 46

Apply (3.8) at `L = d^4 / (2C)` to a path between the fixed outer columns.
The event quantifies over proofs of the endpoint order, hence it is empty if
the displacement is negative.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology

namespace LPP.Tube
open Shape LowerTail

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p A C V L z d σ : ℝ}
  {m M : ℤ} {K : ℕ} {x y : Site}

/-- The escape estimate for two fixed endpoints at an arbitrary location. -/
theorem fixed_connection_escape (hμ : ConditionB μ) (hp : (∫ t, t ∂μ) < p)
    {hM : 0 < M} (hV : costScale μ p hM ≤ V) (hL : 1 ≤ L) (hz : 1 ≤ z)
    (hy : y.2 = x.2 + M - 1)
    (hfar : L * widthAt μ p hM V ≤ |((y.1 - x.1 : ℤ) : ℝ) - firstMin μ p hM|) :
    (iid μ).real {ω | ∃ k : x ≤ y, -(z * V) < rowValue ω p (price μ p) k} ≤
      192 * (z / L + 1 / Real.sqrt L) := by
  let S := {i : ℕ | L * widthAt μ p hM V ≤ |(i : ℝ) - firstMin μ p hM|}
  let T := reachesScore p (price μ p) hM S (-(z * V))
  have ht : (iid μ).real (translate x ⁻¹' T) = (iid μ).real T :=
    (iid_translate μ x).measureReal_preimage (measurableSet_reachesScore ..).nullMeasurableSet
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (ht.le.trans
    (escape_bound hμ hp hV hL hz))
  rintro ω ⟨k, hk⟩
  rw [rowValue_translate ω _ _ hM k hy] at hk
  have he : ((y.1 - x.1).toNat : ℤ) = y.1 - x.1 :=
    Int.toNat_of_nonneg (sub_nonneg.mpr k.1)
  refine ⟨(y.1 - x.1).toNat, ?_, ?_⟩
  · change L * widthAt μ p hM V ≤ |((y.1 - x.1).toNat : ℝ) - firstMin μ p hM|
    rwa [← Int.cast_natCast (y.1 - x.1).toNat, he]
  · simpa only [he] using hk.le

private theorem simplify_escape_rhs (hd : 0 < d) (hC : 0 < C) :
    5 * d ^ 3 / (d ^ 4 / (2 * C)) + 1 / Real.sqrt (d ^ 4 / (2 * C)) =
      10 * C / d + Real.sqrt (2 * C) / d ^ 2 := by
  congr 1
  · field_simp
    ring
  · rw [Real.sqrt_div (by positivity), show d ^ 4 = (d ^ 2) ^ 2 by ring,
      Real.sqrt_sq (sq_nonneg _), one_div_div]

/-- The bound on the connection event for either sign and any center.
The outer height is `M = (2K+2)m` and the relative tube width is `D = d^4`. -/
theorem wide_outer_escape (hμ : ConditionB μ) (hp : (∫ t, t ∂μ) < p)
    {hm : 0 < m} (hA : costScale μ p hm ≤ A)
    {hM : 0 < (2 * (K : ℤ) + 2) * m} (hV : costScale μ p hM ≤ V) (hAV : A ≤ V)
    (hC : 0 < C) (hw : (widthAt μ p hM V : ℝ) ≤ C * widthAt μ p hm A)
    (hj : |(firstMin μ p hM : ℝ) - (((2 * (K : ℤ) + 2) * m : ℤ) : ℝ) *
      outerSlope μ p hm| ≤ C * widthAt μ p hm A)
    (hσ : |σ| = 1) (hd : 1 ≤ d) (hD : 2 * (C + 2 * K + 1) ≤ d ^ 4) (γ : ℝ) :
    let w := widthAt μ p hm A
    let a := outerMidpoint μ p hm A
    let ν := outerSlope μ p hm
    let x : Site := (lowerOuterColumn γ K a, -(K * m))
    let y : Site := (upperOuterColumn (γ + σ * d ^ 4 * w) m ν K a, (2 + (K : ℤ)) * m - 1)
    (iid μ).real {ω | ∃ k : x ≤ y, -(5 * d ^ 3 * A) < rowValue ω p (price μ p) k} ≤
      192 * (10 * C / d + Real.sqrt (2 * C) / d ^ 2) := by
  intro w a ν x y
  have hd' := zero_lt_one.trans_le hd
  have hL : 1 ≤ d ^ 4 / (2 * C) := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [hD, Nat.cast_nonneg (α := ℝ) K]
  have hz : 1 ≤ 5 * d ^ 3 := by
    linarith only [one_le_pow₀ hd (n := 3)]
  have hy : y.2 = x.2 + (2 * (K : ℤ) + 2) * m - 1 := by
    dsimp only [x, y]
    ring
  have hfar : d ^ 4 / (2 * C) * widthAt μ p hM V ≤
      |((y.1 - x.1 : ℤ) : ℝ) - firstMin μ p hM| := by
    refine (mul_le_mul_of_nonneg_left hw (zero_le_one.trans hL)).trans ?_
    rw [show d ^ 4 / (2 * C) * (C * w) = d ^ 4 * w / 2 by field_simp]
    exact wide_outer_displacement hμ hp hA hj hσ hD γ
  rw [← simplify_escape_rhs hd' hC]
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
    (fixed_connection_escape hμ hp hV hL hz hy hfar)
  rintro ω ⟨k, hk⟩
  exact ⟨k, (neg_le_neg (mul_le_mul_of_nonneg_left hAV (by positivity : 0 ≤ 5 * d ^ 3))).trans_lt hk⟩

theorem wide_escape_tendsto (C : ℝ) :
    Tendsto (fun d : ℝ => 192 * (10 * C / d + Real.sqrt (2 * C) / d ^ 2)) atTop (𝓝 0) := by
  simpa using (tendsto_const_nhds (x := (192 : ℝ))).mul
    (((tendsto_const_nhds (x := 10 * C)).div_atTop tendsto_id).add
      ((tendsto_const_nhds (x := Real.sqrt (2 * C))).div_atTop
        (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0))))

end LPP.Tube
