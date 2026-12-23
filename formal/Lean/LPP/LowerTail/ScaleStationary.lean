module

public import LPP.LowerTail.ScalesRegular
public import LPP.Stationary.Reduction
import Mathlib.Tactic.Linarith

/-!
# Stationary increments inside the width of a cost band

Proved, (3.9) on pp. 38–39, for any stationary law with the recovery,
integrability and mean properties of Lemma 3.1. The negative part of a
centered increment to a point one step above the slab is bounded by
the negative part of the corresponding endpoint score. Centering turns
this into a first absolute moment estimate. Two such estimates and
stationarity give the horizontal bound for every band level.
The existence corollary is conditional on the finite profile comparison.
-/

@[expose] public section
noncomputable section

open MeasureTheory

namespace LPP.LowerTail
open Shape Stationary

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p V : ℝ} {m : ℤ}
    {ν : ProbabilityMeasure State} (hμ : ConditionB μ) (hp : (∫ x, x ∂μ) < p)
    (h : RecoveringLaw (iidLaw μ) ν)
    (hint : ∀ v, Integrable (fromZero v) (ν : Measure State))
    (hmean : ∀ x y : Site, (∫ s, increment s x y ∂(ν : Measure State)) =
      p * (y - x).1 + price μ p * (y - x).2)

include hμ hp h hint hmean in
theorem stationary_endpoint_absMean (hm : 0 < m) (j : ℕ) :
    (∫ s, |increment s 0 (j, m) - (p * j + price μ p * m)| ∂(ν : Measure State)) ≤
      2 * (endpointCost μ p hm j + freeAbsMean μ p hm) := by
  let q := price μ p
  let X (s : State) := fromZero (j, m) s - (p * j + q * m)
  let R (ω : Environment) := endpointValue ω p q hm (Int.natCast_nonneg j)
  have hX : Integrable X (ν : Measure State) := (hint _).sub (integrable_const _)
  have hc : (∫ s, X s ∂(ν : Measure State)) = 0 := by
    unfold X
    rw [integral_sub (hint _) (integrable_const _)]
    simp [fromZero, hmean, q]
  have hw : MeasurePreserving weights (ν : Measure State) (iid μ) :=
    ⟨continuous_weights.measurable, congrArg ProbabilityMeasure.toMeasure h.marginal⟩
  have hR : Measurable R :=
    measurable_rowValue_of_rows (W := id) p q _ fun v _ _ ↦ measurable_pi_apply v
  have hn : Measurable (fun ω ↦ (R ω)⁻) := hR.neg.sup_const 0
  have hi : Integrable (fun ω ↦ (R ω)⁻) (iid μ) :=
    (integrable_endpoint hμ p q hm (Int.natCast_nonneg j)).neg.sup (integrable_const _)
  have he := integral_map_of_stronglyMeasurable hw.measurable
    (μ := (ν : Measure State)) hn.stronglyMeasurable
  rw [hw.map_eq] at he
  change (∫ s, |X s| ∂(ν : Measure State)) ≤ _
  rw [integral_abs_eq_two_mul_integral_negPart_add_integral hX, hc, add_zero]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine le_trans ?_ (endpoint_loss_le hμ hp hm j)
  refine le_trans ?_ he.ge
  refine integral_mono_ae (hX.neg.sup (integrable_const _))
    ((hw.integrable_comp hn.aestronglyMeasurable).mpr hi) ?_
  filter_upwards [h.dominates] with s hs
  have hxy : (0 : Site) ≤ ((j : ℤ), m - 1) := ⟨Int.natCast_nonneg _, by change 0 ≤ m - 1; omega⟩
  have hv : (0 : Site) ≤ ((j : ℤ), m) := ⟨Int.natCast_nonneg _, hm.le⟩
  have hr : R (weights s) ≤ passage (weights s) hv - p * j - q * m := by
    simpa [R, north, endpointValue, rowValue] using rowValue_le_passage (weights s) p q hxy
  apply negPart_anti
  change R (weights s) ≤ increment s 0 (j, m) - (p * j + q * m)
  linarith only [hr, hs _ _ hv]

include hμ hp h hint hmean in
theorem stationary_widthAt_bound {hm : 0 < m} (hV : costScale μ p hm ≤ V) {k : ℕ}
    (hk : k < widthAt μ p hm V) :
    (∫ s, |increment s 0 (k, 0) - p * k| ∂(ν : Measure State)) ≤ 12 * V := by
  obtain ⟨i, hi, hj⟩ := pair_in_costBand hμ hp hV hk
  let X (j : ℕ) (s : State) := fromZero (j, m) s - (p * j + price μ p * m)
  have hiX (j : ℕ) : Integrable (X j) (ν : Measure State) :=
    (hint _).sub (integrable_const _)
  have hb (j : ℕ) (hj : j ∈ costBand μ p hm V) :
      (∫ s, |X j s| ∂(ν : Measure State)) ≤ 6 * V := by
    refine (stationary_endpoint_absMean hμ hp h hint hmean hm j).trans ?_
    change endpointCost μ p hm j ≤ 2 * V at hj
    linarith only [hj, (freeAbsMean_le_scale hμ hp hm).trans hV]
  have he : (∫ s, |increment s 0 (k, 0) - p * k| ∂(ν : Measure State)) =
      ∫ s, |X (i + k) s - X i s| ∂(ν : Measure State) := by
    have ht := h.preserving (i, m)
    have hc : Continuous (fun s ↦ |increment s 0 (k, 0) - p * k|) :=
      ((continuous_fromZero _).sub continuous_const).abs
    have he := integral_map_of_stronglyMeasurable ht.measurable
      (μ := (ν : Measure State)) hc.stronglyMeasurable
    rw [ht.map_eq] at he
    rw [he]
    apply integral_congr_ae
    filter_upwards with s
    have ha : ((k, 0) : Site) + ((i : ℤ), m) = ((↑(i + k) : ℤ), m) := by
      simp [Prod.mk_add_mk, add_comm]
    rw [shift_increment, zero_add, ha]
    congr 1
    simp only [X, fromZero, Nat.cast_add, mul_add]
    linarith only [increment_add s 0 ((i, m) : Site) ((i : ℤ) + k, m)]
  rw [he]
  refine le_trans (integral_mono ((hiX _).sub (hiX _)).abs
    ((hiX _).abs.add (hiX _).abs) (fun s ↦ abs_sub _ _)) ?_
  rw [integral_add' (hiX (i + k)).abs (hiX i).abs]
  linarith only [hb i hi, hb (i + k) hj]

include hμ hp h hint hmean in
/-- Proposition 3.3, inequality (3.9). -/
theorem stationary_width_bound {hm : 0 < m} {k : ℕ} (hk : k < width μ p hm) :
    (∫ s, |increment s 0 (k, 0) - p * k| ∂(ν : Measure State)) ≤
      12 * costScale μ p hm :=
  stationary_widthAt_bound hμ hp h hint hmean le_rfl hk

include hμ hp in
theorem stationary_width_of_comparison (hc : ∀ n : ℕ, 0 < n → ProfileComparison μ p n) :
    ∃ ν : ProbabilityMeasure State, RecoveringLaw (iidLaw μ) ν ∧
      HorizontalMoments ν p (horizontalConstant (p+1)) ∧
      (∀ v, Integrable (fromZero v) (ν : Measure State)) ∧
      (∀ x y : Site, (∫ s, increment s x y ∂(ν : Measure State)) =
        p * (y - x).1 + price μ p * (y - x).2) ∧
      (∀ {m : ℤ} (hm : 0 < m) {k : ℕ}, k < width μ p hm →
        (∫ s, |increment s 0 (k, 0) - p * k| ∂(ν : Measure State)) ≤
          12 * costScale μ p hm) := by
  obtain ⟨ν, h, hmom, hi, he, -⟩ := stationary_of_comparison hμ hp hc
  exact ⟨ν, h, hmom, hi, he, fun {_} _ {_} hk ↦ stationary_width_bound hμ hp h hi he hk⟩

end LPP.LowerTail
