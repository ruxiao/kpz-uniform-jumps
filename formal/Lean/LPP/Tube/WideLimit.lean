module

public import LPP.Tube.CutBasic
public import LPP.Tube.WideGeometryEscape
public import LPP.Tube.Maximum
import Mathlib.Tactic.Linarith

/-!
# Vanishing probability of crossing a wide tube, p. 46

We use the parameter `d` with relative width `D = d^4`. The threshold is then
`-d^3 A`. Both outer connection columns are deterministic because each endpoint
of a crossing is near its prescribed transverse point.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology

namespace LPP.Tube
open LowerTail Shape

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {m : ℤ} {w K : ℕ}
  {p p₀ p₁ ν γ σ d a A R C η : ℝ}

/-- If the crossing probability is at least `η`, selecting exactly that
mass gives a lower bound for the sum of the cap and connection probabilities. -/
theorem OuterRows.wide_selection (o : OuterRows μ p m ν w K a A R C)
    (hμ : ConditionB μ) (ha : 0 < A) (hd : 0 < d) (hC : 8 * C ≤ d ^ 3)
    (hη : 0 < η) (hη' : η ≤ 1 / 4)
    (hprob : η ≤ (iid μ).real (above (crossings m ν γ (d ^ 4) w R σ)
      p (price μ p) (-(d ^ 3 * A)))) :
    η / 2 ≤
      (iid μ).real (above (pieces (tube m ν γ (3 * d ^ 4) w)) p (price μ p) (d ^ 3 * A)) +
      (iid μ).real {ω | ∃ k : lowerSite m K a γ ≤ upperSite m ν K a (γ + σ * d ^ 4 * w),
        -(5 * d ^ 3 * A) < rowValue ω p (price μ p) k} := by
  let E := crossings m ν γ (d ^ 4) w R σ
  have hf : E.Finite := crossings_finite ..
  obtain ⟨h, hh, he⟩ := exists_tail_level (continuous_above hμ hf p (price μ p))
    (tendsto_above_atTop hμ hf p (price μ p)) hη hprob
  have hs := o.connect hμ ha (show 0 < d ^ 3 by positivity)
    (E := E) (γ := γ) (D := 3 * d ^ 4) (fun _ hb => hb.1) h (d ^ 3 * A)
    (fun _ => γ) (fun _ => γ + σ * d ^ 4 * w) (fun b => b.property.2.1)
    (fun b => b.property.2.2)
  dsimp only at hs he
  rw [he] at hs
  have hc : C / d ^ 3 ≤ 1 / 8 := (div_le_iff₀ (by positivity)).mpr
    (by linarith only [hC])
  have hl : η / 2 ≤ η - η ^ 2 - 2 * (C / d ^ 3) * η := by
    linarith only [mul_le_mul_of_nonneg_right hc hη.le, mul_le_mul_of_nonneg_right hη' hη.le]
  refine hl.trans (hs.trans (add_le_add le_rfl (measureReal_mono ?_)))
  rintro ω ⟨b, c, k, hk⟩
  exact ⟨k, (show -(5 * d ^ 3 * A) ≤ 2 * h - d ^ 3 * A - 2 * (d ^ 3 * A)
    by linarith only [hh]).trans_lt hk⟩

private theorem wide_cap_scale (hd : 0 < d) (ha : 0 < A) :
    d / 2 * (Real.sqrt (3 * d ^ 4) * A) ≤ d ^ 3 * A := by
  have hs : Real.sqrt (3 * d ^ 4) ≤ 2 * d ^ 2 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt (by positivity)]
    linarith only [show 0 ≤ d ^ 4 by positivity]
  linarith only [mul_le_mul_of_nonneg_right hs (show 0 ≤ d * A by positivity)]

private theorem wide_cap_tendsto {c : ℝ} (hc : 0 < c) :
    Tendsto (fun d : ℝ => 2 * Real.exp (-c * (d / 2))) atTop (𝓝 0) := by
  have ht : Tendsto (fun d : ℝ => c * (d / 2)) atTop atTop :=
    (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2)).const_mul_atTop hc
  simpa only [Function.comp_def, neg_mul, mul_zero] using
    (tendsto_const_nhds (x := (2 : ℝ))).mul (Real.tendsto_exp_neg_atTop_nhds_zero.comp ht)

/-- Uniform convergence for the crossing maximum `J` at threshold `-D^(3/4) A`
with `D = d^4`. A single cutoff applies to both signs and every center, height,
admissible cost scale and label in the given interval. -/
theorem wide_limit (hμ : ConditionB μ) (hp₀ : (∫ t, t ∂μ) < p₀) (hI : p₀ ≤ p₁)
    (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ d : ℝ in atTop, ∀ p ∈ Icc p₀ p₁, ∀ {m : ℤ} (hm : 0 < m) {A : ℝ},
      costScale μ p hm ≤ A → ∀ γ σ : ℝ, |σ| = 1 →
        (iid μ).real (above (crossings m (outerSlope μ p hm) γ (d ^ 4)
          (widthAt μ p hm A) R σ) p (price μ p) (-(d ^ 3 * A))) ≤ ε := by
  obtain ⟨K, n, C, _, _, _, ho⟩ := outer_connections hμ hp₀ hI R
  obtain ⟨c, hc, ht⟩ := tube_maximum hμ hp₀ hI
  let B : ℝ := 64000004 ^ n
  have hB : 0 < B := by unfold B; positivity
  let η := min ε (1 / 4)
  have hη : 0 < η := lt_min hε (by norm_num)
  have he := (wide_cap_tendsto hc).add (wide_escape_tendsto B)
  rw [zero_add] at he
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (tendsto_pow_atTop (by norm_num : (3 : ℕ) ≠ 0)).eventually (eventually_ge_atTop (8 * C)),
    (tendsto_pow_atTop (by norm_num : (4 : ℕ) ≠ 0)).eventually
      (eventually_ge_atTop (2 * (B + 2 * K + 1))),
    he.eventually (gt_mem_nhds (half_pos hη))] with d hd hC hD he'
  intro p hp m hm A hA γ σ hσ
  have hp' := hp₀.trans_le hp.1
  have ha := (costScale_pos hμ hp' hm).trans_le hA
  have hd' := zero_lt_one.trans_le hd
  obtain ⟨hl, hu, hM, hv, _, hw, hj⟩ := ho p hp hm hA
  have o : OuterRows μ p m (outerSlope μ p hm) (widthAt μ p hm A) K
      (outerMidpoint μ p hm A) A R C := ⟨hl, hu⟩
  have hv' : A ≤ 4 ^ n * A := le_mul_of_one_le_left ha.le (one_le_pow₀ (by norm_num))
  have hconn := wide_outer_escape hμ hp' hA hv hv' hB hw hj hσ hd hD γ
  have hcap := ht p hp hm hA γ (3 * d ^ 4) (d / 2)
    (by linarith only [one_le_pow₀ hd (n := 4)]) (half_pos hd').le
  by_contra! high
  have hs := o.wide_selection (γ := γ) (σ := σ) hμ ha hd' hC hη (min_le_right _ _)
    ((min_le_left _ _).trans high.le)
  exact (not_lt_of_ge (hs.trans (add_le_add
    ((measureReal_mono (above_antitone _ _ _ (wide_cap_scale hd' ha))).trans hcap) hconn))) he'

end LPP.Tube
