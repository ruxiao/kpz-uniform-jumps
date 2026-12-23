module

public import LPP.Shape.Concentration
public import LPP.Shape.Cost
public import LPP.Shape.Support
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Long horizontal displacements in a slab, p. 36

Proved uniformly for all labels above a fixed lower bound `p₀` greater
than the mean. A plane with horizontal coefficient strictly between the
mean and `p₀` leaves a linear gap for long displacements. Applying the
passage tail to the path extended by one north step gives exponential decay.
We drop the vertical penalty before taking the tail. The resulting estimate
also controls the excess over the vertical path for all labels at once.
-/

@[expose] public section

open MeasureTheory Real Set
open scoped ENNReal

noncomputable section

namespace LPP.LowerTail
open Shape

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p₀ p q C c z : ℝ} {m j : ℤ} {N : ℕ}

/-- The same cutoff and linear gap work on the entire half-line of labels. -/
structure FarBound (μ : Measure ℝ) [IsProbabilityMeasure μ] (p₀ C c : ℝ) : Prop where
  label : (∫ x, x ∂μ) < p₀
  cutoff_pos : 0 < C
  margin_pos : 0 < c
  margin_le : c ≤ 1
  gap : ∀ {m j : ℤ} (hm : 0 < m) (hj : 0 ≤ j), C * m ≤ j →
    g μ (u := (j, m)) ⟨hj, hm.le⟩ + 4 * c * (j + (m : ℝ)) ≤ p₀ * j

theorem exists_farBound (hμ : ConditionB μ) (hp₀ : (∫ x, x ∂μ) < p₀) :
    ∃ C c : ℝ, FarBound μ p₀ C c := by
  obtain ⟨r, hr, hrp⟩ := exists_between hp₀
  let c := min 1 ((p₀ - r) / 8)
  have hc : 0 < c := lt_min zero_lt_one (by linarith)
  have h₁ : 8 * c ≤ p₀ - r := by
    linarith only [show c ≤ (p₀ - r) / 8 from min_le_right _ _]
  let C := (|price μ r| + 4 * c) / (4 * c)
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C, c, hp₀, hC, hc, min_le_left _ _, ?_⟩
  intro m j hm hj h
  have hm' : (0 : ℝ) < m := Int.cast_pos.mpr hm
  have h₂ : (price μ r + 4 * c) * m ≤ 4 * c * j := by
    have he : 4 * c * C = |price μ r| + 4 * c := mul_div_cancel₀ _ (by positivity)
    have hh := mul_le_mul_of_nonneg_left h (show 0 ≤ 4 * c by positivity)
    rw [← mul_assoc, he] at hh
    exact (mul_le_mul_of_nonneg_right (add_le_add (le_abs_self _) le_rfl) hm'.le).trans hh
  have h₃ := mul_le_mul_of_nonneg_right h₁ (show (0 : ℝ) ≤ j from Int.cast_nonneg hj)
  have h₄ := price_lattice hμ hr (u := (j, m)) ⟨hj, hm.le⟩
  dsimp only at h₄
  linarith only [h₂, h₃, h₄]

theorem nonneg_price (hμ : ConditionB μ) (hp : (∫ x, x ∂μ) < p) :
    0 ≤ price μ p := by
  have hz : (0 : ℝ × ℝ) ≤ (0, 1) := ⟨le_rfl, zero_le_one⟩
  simpa using (realShape_mem hμ hz).1.trans (price_supports hμ hp _ hz)

theorem endpoint_le_no_penalty (ω : Site → ℝ) (hp : p₀ ≤ p) (q : ℝ) (hm : 0 < m)
    (hj : 0 ≤ j) :
    endpointValue ω p q hm hj + q * m ≤ endpointValue ω p₀ 0 hm hj := by
  simp [endpointValue, rowValue]
  linarith only [mul_le_mul_of_nonneg_right hp (show (0 : ℝ) ≤ j from Int.cast_nonneg hj)]

namespace FarBound

variable (h : FarBound μ p₀ C c) (hμ : ConditionB μ)

include h hμ

/-- The same gap gives linear growth of the endpoint cost. -/
theorem cost_lower (hp : p₀ ≤ p) (hm : 0 < m) (hj : 0 ≤ j) (hfar : C * m ≤ j) :
    4 * c * (j + (m : ℝ)) ≤ cost μ p (price μ p) hm hj := by
  refine le_trans ?_ (Shape.cost_lower hμ p (price μ p) hm hj)
  have h₁ := mul_le_mul_of_nonneg_right hp (show (0 : ℝ) ≤ j from Int.cast_nonneg hj)
  have h₂ := mul_nonneg (nonneg_price hμ (h.label.trans_le hp))
    (show (0 : ℝ) ≤ m from Int.cast_nonneg hm.le)
  linarith only [h₁, h₂, h.gap hm hj hfar]

/-- The vertical penalty is omitted on the left, so this estimate can
also be used when comparing the endpoint to a zero-displacement path. -/
theorem endpoint_tail (hm : 0 < m) (hj : 0 ≤ j) (hfar : C * m ≤ j) (hz : 0 ≤ z) :
    (iid μ).real {ω | -c * (j + (m : ℝ)) + z ≤ endpointValue ω p₀ 0 hm hj} ≤
      2 * exp (-(2 * c ^ 2) * (j + (m : ℝ) + z)) := by
  have hu : (0 : Site) ≤ (j, m) := ⟨hj, hm.le⟩
  have hl : layer 0 < layer (j, m) := by simp [layer]; omega
  let n := (j : ℝ) + m
  have hn : 0 < n := add_pos_of_nonneg_of_pos (Int.cast_nonneg hj) (Int.cast_pos.mpr hm)
  have hs : 0 < c * n := mul_pos h.margin_pos hn
  have he : meanPassage μ hu ≤ g μ hu := by
    simpa only [expected, Nat.cast_one, div_one, one_smul] using
      expected_div_le_shape hμ hu (n := 1) one_ne_zero
  have ht := passage_tail hμ hu hl (mul_nonneg h.margin_pos.le (add_nonneg hn.le hz))
  have hh : ((layer (j, m) - layer 0 : ℤ) : ℝ) = n := by simp [layer, n]
  rw [hh] at ht
  have hpow : -2 * (c * (n + z)) ^ 2 / n ≤ -(2 * c ^ 2) * (n + z) := by
    rw [div_le_iff₀ hn]
    linarith only [mul_nonneg (sq_nonneg c) (mul_nonneg (add_nonneg hn.le hz) hz)]
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  rw [ofReal_measureReal]
  refine (measure_mono ?_).trans (ht.trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hpow) (by norm_num))))
  intro ω hω
  have hxy : (0 : Site) ≤ (j, m - 1) := ⟨hj, by change 0 ≤ m - 1; omega⟩
  have hr : endpointValue ω p₀ 0 hm hj ≤ passage ω hu - p₀ * j := by
    simpa [north, endpointValue, rowValue] using rowValue_le_passage ω p₀ 0 hxy
  have hg : g μ hu + 4 * c * n ≤ p₀ * j := h.gap hm hj hfar
  change -c * n + z ≤ endpointValue ω p₀ 0 hm hj at hω
  change c * (n + z) < |passage ω hu - meanPassage μ hu|
  apply lt_of_lt_of_le _ (le_abs_self _)
  linarith only [he, hs, hr, hg, hω, mul_le_mul_of_nonneg_right h.margin_le hz]

/-- The label may be chosen after seeing the weights. -/
theorem uniform_endpoint_tail (hm : 0 < m) (hj : 0 ≤ j) (hfar : C * m ≤ j) (hz : 0 ≤ z) :
    (iid μ).real {ω | ∃ p ≥ p₀, -c * (j + (m : ℝ)) + z ≤ endpointValue ω p (price μ p) hm hj} ≤
      2 * exp (-(2 * c ^ 2) * (j + (m : ℝ) + z)) := by
  refine (measureReal_mono ?_).trans (h.endpoint_tail hμ hm hj hfar hz)
  rintro ω ⟨p, hp, hω⟩
  have hq := mul_nonneg (nonneg_price hμ (h.label.trans_le hp))
    (show (0 : ℝ) ≤ m from Int.cast_nonneg hm.le)
  exact hω.trans ((le_add_of_nonneg_right hq).trans (endpoint_le_no_penalty ω hp _ hm hj))

/-- The geometric series factor for summing over the displacement. -/
def tailFactor (c : ℝ) : ℝ := 2 / (1 - exp (-(2 * c ^ 2)))

omit hμ in
theorem tailFactor_pos : 0 < tailFactor c := by
  have hn : 0 < 2 * c ^ 2 := mul_pos (by norm_num) (sq_pos_of_pos h.margin_pos)
  exact div_pos (by norm_num) (sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos hn)))

/-- A simultaneous upper tail for every displacement beyond the cutoff.
The threshold uses a linear negative drift and a nonnegative excess. -/
theorem summed_tail (hm : 0 < m) (hfar : C * m ≤ N) (hz : 0 ≤ z) :
    (iid μ).real {ω | ∃ j : ℕ, N ≤ j ∧ -c * ((j : ℝ) + m) + z ≤
      endpointValue ω p₀ 0 hm (Int.natCast_nonneg j)} ≤
      tailFactor c * exp (-(2 * c ^ 2) * ((N : ℝ) + m + z)) := by
  let r := exp (-(2 * c ^ 2))
  let b := exp (-(2 * c ^ 2) * ((N : ℝ) + m + z))
  have hr : 0 < r := exp_pos _
  have hb : 0 < b := exp_pos _
  have hr₁ : r < 1 := exp_lt_one_iff.mpr (neg_neg_of_pos
    (mul_pos (by norm_num) (sq_pos_of_pos h.margin_pos)))
  let A (k : ℕ) := {ω | -c * (((N + k : ℕ) : ℝ) + m) + z ≤
    endpointValue ω p₀ 0 hm (Int.natCast_nonneg (N + k))}
  have hA (k : ℕ) : iid μ (A k) ≤ ENNReal.ofReal (2 * b * r ^ k) := by
    have hNk : C * m ≤ (((N + k : ℕ) : ℤ) : ℝ) := by
      rw [Int.cast_natCast]
      exact hfar.trans (Nat.cast_le.mpr (Nat.le_add_right _ _))
    have htail := h.endpoint_tail hμ hm (Int.natCast_nonneg (N + k)) hNk hz
    simp only [Int.cast_natCast] at htail
    rw [← ofReal_measureReal (measure_ne_top (iid μ) (A k))]
    refine ENNReal.ofReal_le_ofReal (htail.trans_eq ?_)
    unfold b r
    rw [mul_assoc, ← exp_nat_mul, ← exp_add, Nat.cast_add]
    congr 2
    ring
  have hs := (hasSum_geometric_of_lt_one hr.le hr₁).mul_left (2 * b)
  have he : tailFactor c * b = ∑' k : ℕ, 2 * b * r ^ k := by
    rw [hs.tsum_eq]
    change 2 / (1 - r) * b = _
    rw [div_eq_mul_inv]
    ring
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg h.tailFactor_pos.le hb.le)).mp
  rw [ofReal_measureReal, he, ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hs.summable]
  refine (measure_mono ?_).trans ((measure_iUnion_le A).trans (tsum_le_tsum hA))
  rintro ω ⟨j, hj, hω⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
  exact mem_iUnion.mpr ⟨k, hω⟩

end FarBound
end LPP.LowerTail
