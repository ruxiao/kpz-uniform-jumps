module

public import LPP.LowerTail.OuterBand
public import LPP.LowerTail.SlabTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Independent tests and extension costs on a common horizon, pp. 43–44 -/

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace LPP.LowerTail
open Shape

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {m : ℤ} {p P V z : ℝ} {K j : ℕ}

theorem slabTest_inter (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (p q : ℝ) (hm : 0 < m) (N : ℕ) (Z : ℝ) {d e : Site} (hle : d.2 + m ≤ e.2) :
    (iid μ).real (slabTest p q hm N Z d ∩ slabTest p q hm N Z e) =
      (iid μ).real (slabTest p q hm N Z d) * (iid μ).real (slabTest p q hm N Z e) := by
  have hj := joinRows_preserving μ e.2
  have eq : joinRows e.2 ⁻¹' (slabTest p q hm N Z d ∩ slabTest p q hm N Z e) =
      slabTest p q hm N Z d ×ˢ slabTest p q hm N Z e := by
    ext w
    exact and_congr (slabTest_congr_rows p q hm N Z d
      (fun v _ h => ite_eq_left (h.trans_le hle)))
      (slabTest_congr_rows p q hm N Z e (fun v h _ => ite_eq_right (not_lt.mpr h)))
  have ha := (measurableSet_slabTest p q hm N Z d).inter (measurableSet_slabTest p q hm N Z e)
  have he := map_measureReal_apply (μ := (iid μ).prod (iid μ)) hj.measurable ha
  rw [hj.map_eq, eq, measureReal_prod_prod] at he
  exact he

/-- Uniform for all prices up to P. -/
def testScale (μ : Measure ℝ) [IsProbabilityMeasure μ] (P : ℝ) :=
  128 * (4 + |P| / weightSpread μ)

variable (hμ : ConditionB μ)
include hμ

theorem testScale_lower (P : ℝ) : 512 ≤ testScale μ P := by
  have h := div_nonneg (abs_nonneg P) (weightSpread_pos hμ).le
  unfold testScale
  linarith

variable (hp : (∫ x, x ∂μ) < p) {hm : 0 < m} (hV : costScale μ p hm ≤ V)
  (hK : 0 < K) (hz : (K : ℝ) * testScale μ P ≤ z)
include hp hV hK hz

theorem test_free_cost (hj : 0 < j) (hjK : j ≤ 3*K) :
    freeAbsMean μ p (mul_pos (Int.natCast_pos.mpr hj) hm) ≤ z*V/16 := by
  have h0 := (costScale_pos hμ hp hm).trans_le hV
  have hz' := (mul_le_mul_of_nonneg_left (testScale_lower hμ P) (Nat.cast_nonneg K)).trans hz
  have hj' : (j : ℝ) ≤ 3*(K : ℝ) := by exact_mod_cast hjK
  refine (freeAbsMean_mul hμ hp hm hj).trans ?_
  rw [mul_div_right_comm]
  exact mul_le_mul (by linarith only [hz', hj', Nat.cast_nonneg (α := ℝ) K])
    ((freeAbsMean_le_scale hμ hp hm).trans hV) (freeAbsMean_pos hμ hp hm).le
    (by have : 0 ≤ z := le_trans (by positivity) hz'; positivity)

theorem test_prefix_cost (hpP : p ≤ P) (hl : K ≤ j) (hu : j < 2*K)
    (i : ℕ) (hi : j*bandLeft μ p hm V ≤ i)
    (hi' : i ≤ j*bandLeft μ p hm V + K*widthAt μ p hm V) :
    (∫ ω, (endpointValue ω p (price μ p)
      (mul_pos (Int.natCast_pos.mpr (hK.trans_le hl)) hm) (Int.natCast_nonneg i))⁻ ∂iid μ)
      ≤ z*V/16 := by
  have hj := hK.trans_le hl
  have h0 := (costScale_pos hμ hp hm).trans_le hV
  have hδ := weightSpread_pos hμ
  have ht := endpointCost_outer_slabs hμ hp hV (hpP.trans (le_abs_self P)) hj hi
    (by rw [mul_add]; exact hi'.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hl) _))
  have hf := (freeAbsMean_mul hμ hp hm hj).trans
    (mul_le_mul_of_nonneg_left ((freeAbsMean_le_scale hμ hp hm).trans hV) (by positivity))
  refine (endpoint_loss_le hμ hp _ i).trans ((add_le_add ht hf).trans ?_)
  have hj' : (j : ℝ) ≤ 2*(K : ℝ) := by exact_mod_cast hu.le
  have hk : 0 ≤ |P| / weightSpread μ := by positivity
  have hc : (j : ℝ) * (4 + |P| / weightSpread μ) ≤ z/16 := by
    have hh := mul_le_mul_of_nonneg_right hj' (show 0 ≤ 4 + |P| / weightSpread μ by positivity)
    unfold testScale at hz
    linarith only [hh, hz, mul_nonneg (Nat.cast_nonneg (α := ℝ) K) hk,
      Nat.cast_nonneg (α := ℝ) K]
  linarith only [mul_le_mul_of_nonneg_right hc h0.le]

theorem test_rare :
    (iid μ).real (freeHigh p (price μ p)
      (mul_pos (Int.natCast_pos.mpr (show 0 < 2*K+1 by omega)) hm) (z*V/2)) ≤ 1/8 := by
  have h0 := (costScale_pos hμ hp hm).trans_le hV
  have hz0 := lt_of_lt_of_le (mul_pos (Nat.cast_pos.mpr hK)
    (lt_of_lt_of_le (by norm_num) (testScale_lower hμ P))) hz
  have hh := mul_pos (Int.natCast_pos.mpr (show 0 < 2*K+1 by omega)) hm
  have ht := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
    (freeScore_spec hμ hp hh).2.1.abs (z*V/2)
  refine (measureReal_mono (s₂ := {ω | z*V/2 ≤ |freeScore p (price μ p) hh ω|})
    ?_).trans ?_
  · intro ω h
    change z*V/2 < freeScore p (price μ p) hh ω at h
    exact h.le.trans (le_abs_self _)
  apply le_of_mul_le_mul_left _ (show 0 < z*V/2 by positivity)
  exact ht.trans ((test_free_cost hμ hp hV hK hz (show 0 < 2*K+1 by omega)
    (by omega)).trans_eq (by ring))

end LPP.LowerTail
