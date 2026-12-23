module

public import LPP.LowerTail.ScalesWidth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Endpoint moments and continuity of the scales

Proved, pp. 36 and 39. The free maximum bounds the positive part of
every fixed-displacement score. Comparing endpoint costs at a common
minimizer gives a Lipschitz estimate for the minimum on every half-line
bounded away from the mean.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped NNReal

namespace LPP.LowerTail
open Shape

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p p₀ : ℝ} {m : ℤ} (hμ : ConditionB μ)
include hμ

theorem endpoint_absMean_le (hp : (∫ x, x ∂μ) < p) (hm : 0 < m) (j : ℕ) :
    absMean (iid μ) (fun ω ↦ endpointValue ω p (price μ p) hm (Int.natCast_nonneg j)) ≤
      endpointCost μ p hm j + 2 * freeAbsMean μ p hm := by
  have hi := integrable_endpoint hμ p (price μ p) hm (Int.natCast_nonneg j)
  obtain ⟨he, hu, -⟩ := freeScore_spec hμ hp hm
  have h : (∫ ω, |endpointValue ω p (price μ p) hm (Int.natCast_nonneg j)| ∂iid μ) ≤
      ∫ ω, 2 * |freeScore p (price μ p) hm ω| -
        endpointValue ω p (price μ p) hm (Int.natCast_nonneg j) ∂iid μ := by
    refine integral_mono_ae hi.abs ((hu.abs.const_mul _).sub hi) ?_
    filter_upwards [he] with ω hω
    have h₁ := ((free_le_iff hω _).mp le_rfl j).trans (le_abs_self _)
    change |endpointValue ω p (price μ p) hm (Int.natCast_nonneg j)| ≤
      2 * |freeScore p (price μ p) hm ω| - endpointValue ω p (price μ p) hm _
    rw [abs_le]
    constructor <;> linarith only [h₁, abs_nonneg (freeScore p (price μ p) hm ω)]
  rw [integral_sub (hu.abs.const_mul _) hi, integral_const_mul] at h
  unfold endpointCost cost freeAbsMean absMean
  linarith only [h]

theorem endpoint_loss_le (hp : (∫ x, x ∂μ) < p) (hm : 0 < m) (j : ℕ) :
    (∫ ω, (endpointValue ω p (price μ p) hm (Int.natCast_nonneg j))⁻ ∂iid μ) ≤
      endpointCost μ p hm j + freeAbsMean μ p hm := by
  have h := endpoint_absMean_le hμ hp hm j
  have hi := integrable_endpoint hμ p (price μ p) hm (Int.natCast_nonneg j)
  rw [absMean, integral_abs_eq_two_mul_integral_negPart_add_integral hi,
    endpointCost, cost] at h
  unfold endpointCost cost
  linarith only [h]

theorem endpointCost_sub (p s : ℝ) (hm : 0 < m) (j : ℕ) :
    endpointCost μ p hm j - endpointCost μ s hm j =
      (p - s) * j + (price μ p - price μ s) * m := by
  have hp := integrable_endpoint hμ p (price μ p) hm (Int.natCast_nonneg j)
  have hs := integrable_endpoint hμ s (price μ s) hm (Int.natCast_nonneg j)
  unfold endpointCost cost
  rw [neg_sub_neg, ← integral_sub hs hp]
  have he (ω : Site → ℝ) :
      endpointValue ω s (price μ s) hm (Int.natCast_nonneg j) -
        endpointValue ω p (price μ p) hm (Int.natCast_nonneg j) =
        (p - s) * j + (price μ p - price μ s) * m := by
    simp [endpointValue, rowValue]
    ring
  simp_rw [he]
  simp

theorem continuousOn_endpointCost (hm : 0 < m) (j : ℕ) :
    ContinuousOn (fun p ↦ endpointCost μ p hm j) (Ioi (∫ x, x ∂μ)) := by
  intro p hp
  obtain ⟨p₀, hp₀, h⟩ := exists_between (show (∫ x, x ∂μ) < p from hp)
  obtain ⟨_, hK⟩ := price_lipschitz_Ici hμ hp₀
  have hq := hK.continuousOn.continuousAt (Ici_mem_nhds h)
  have he : (fun s ↦ endpointCost μ s hm j) = fun s ↦
      (s - p) * j + (price μ s - price μ p) * m + endpointCost μ p hm j := by
    funext s
    exact sub_eq_iff_eq_add.mp (endpointCost_sub hμ s p hm j)
  rw [he]
  exact (((continuousAt_id.sub continuousAt_const).mul_const _).add
    ((hq.sub continuousAt_const).mul_const _ )).add_const _ |>.continuousWithinAt

theorem minCost_lipschitz_Ici (hp₀ : (∫ x, x ∂μ) < p₀) :
    ∃ K : ℝ≥0, ∀ {m : ℤ} (hm : 0 < m),
      LipschitzOnWith (K * m.toNat) (fun p ↦ minCost μ p hm) (Ici p₀) := by
  obtain ⟨R, hR, hmR⟩ := scales_linear hμ hp₀
  obtain ⟨L, hL⟩ := price_lipschitz_Ici hμ hp₀
  let K : ℝ≥0 := ⟨R + L, add_nonneg hR.le L.coe_nonneg⟩
  refine ⟨K, ?_⟩
  intro m hm
  have hbound (p s : ℝ) (hp : p₀ ≤ p) (hs : p₀ ≤ s) :
      minCost μ p hm - minCost μ s hm ≤ (R + L) * (m : ℝ) * |p - s| := by
    let j := firstMin μ s hm
    have hj : (j : ℝ) ≤ R * m := (hmR s hs hm).1
    have he : endpointCost μ s hm j = minCost μ s hm := firstMin_spec hμ (hp₀.trans_le hs) _
    have hq := hL.dist_le_mul p hp s hs
    rw [Real.dist_eq, Real.dist_eq] at hq
    have h₁ := mul_le_mul (le_abs_self (p - s)) hj (Nat.cast_nonneg _) (abs_nonneg _)
    have h₂ := mul_le_mul_of_nonneg_right ((le_abs_self _).trans hq) (Int.cast_nonneg hm.le)
    rw [← he]
    refine (sub_le_sub (minCost_le hμ (hp₀.trans_le hp) hm j) le_rfl).trans ?_
    rw [endpointCost_sub hμ]
    linarith only [h₁, h₂]
  refine LipschitzOnWith.of_dist_le_mul fun p hp s hs ↦ ?_
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_mul, NNReal.coe_natCast, ← Int.cast_natCast,
    Int.toNat_of_nonneg hm.le, abs_le]
  refine ⟨?_, hbound p s hp hs⟩
  have h := hbound s p hs hp
  rw [abs_sub_comm] at h
  change -((R + L) * (m : ℝ) * |p - s|) ≤ _
  linarith only [h]

theorem continuousOn_minCost (hm : 0 < m) :
    ContinuousOn (fun p ↦ minCost μ p hm) (Ioi (∫ x, x ∂μ)) := by
  intro p hp
  obtain ⟨p₀, hp₀, h⟩ := exists_between (show (∫ x, x ∂μ) < p from hp)
  obtain ⟨_, hK⟩ := minCost_lipschitz_Ici hμ hp₀
  exact ((hK hm).continuousOn.continuousAt (Ici_mem_nhds h)).continuousWithinAt

theorem continuousOn_costScale (hm : 0 < m) :
    ContinuousOn (fun p ↦ costScale μ p hm) (Ioi (∫ x, x ∂μ)) :=
  (continuousOn_minCost hμ hm).add (continuousOn_freeAbsMean hμ hm)

end LPP.LowerTail
