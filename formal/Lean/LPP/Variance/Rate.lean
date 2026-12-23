module

public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The variance rate in §11.2 and §14.8

Let `V k` be the candidate variance at distance `k` and let `q k` be the mass
`D₀ₖ(1)`. The scalar implication on pp. 134 and 171 is proved below.
Its application to LPP is conditional on the initial value, the recurrence
(4.7), the lower bound (5.1), the estimate from (11.1) with constant test
function one, and the identification of `V` with the Busemann variance.

Every sum uses index `i + 1` with `i` in `range m`. No estimate uses `q 0`.
-/

@[expose] public section

open Asymptotics Filter Finset
open scoped Topology

namespace LPP.Variance

variable {V q : ℕ → ℝ} {d δ c C ρ : ℝ}

/-- Proved. A power error is eventually smaller than the lower bound in (5.1). -/
theorem eventually_power_lt_log_bound (hc : 0 < c) (hC : 0 < C) (hρ : 0 < ρ) :
    ∀ᶠ k : ℕ in atTop, C * (k : ℝ) ^ (-ρ) < c / Real.log (2 + (k : ℝ)) ^ 18 := by
  have hshift : (fun x : ℝ => 2 + x) ~[atTop] (fun x => x) :=
    IsEquivalent.refl.const_add_of_norm_tendsto_atTop tendsto_norm_atTop_atTop
  have hlog : (fun x : ℝ => Real.log x ^ 18) =o[atTop] (fun x => x ^ ρ) := by
    simpa only [Real.rpow_natCast] using isLittleO_log_rpow_rpow_atTop (↑(18 : ℕ)) hρ
  have hsmall := ((hshift.log tendsto_id).pow 18).trans_isLittleO hlog
  have hlim : Tendsto (fun k : ℕ => Real.log (2 + (k : ℝ)) ^ 18 / (k : ℝ) ^ ρ)
      atTop (𝓝 0) :=
    hsmall.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlim.eventually_lt_const (div_pos hc hC)] with k hk
  have hp : 0 < Real.log (2 + (k : ℝ)) :=
    Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) k])
  apply (lt_div_iff₀ (pow_pos hp _)).mpr
  rw [Real.rpow_neg (Nat.cast_nonneg k)]
  simpa only [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using (lt_div_iff₀ hC).mp hk

/-- Proved. The same positive lower bound works for every slope with the same
constants in (5.1) and (11.1), as required on compact slope intervals on p. 134. -/
theorem exists_uniform_delta_lower (hc : 0 < c) (hC : 0 < C) (hρ : 0 < ρ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (q : ℕ → ℝ) (δ : ℝ),
      (∀ k : ℕ, 1 ≤ k → c / Real.log (2 + (k : ℝ)) ^ 18 ≤ q k) →
      (∀ k : ℕ, 1 ≤ k → |q k - δ| ≤ C * (k : ℝ) ^ (-ρ)) → ε ≤ δ := by
  obtain ⟨k, hk, hgap⟩ :=
    ((eventually_ge_atTop 1).and (eventually_power_lt_log_bound hc hC hρ)).exists
  refine ⟨_, sub_pos.mpr hgap, ?_⟩
  intro q δ hlower herror
  linarith only [hlower k hk, (abs_le.mp (herror k hk)).2]

/-- Proved. The power estimate from (11.1) implies ordinary convergence. -/
theorem tendsto_mass (hρ : 0 < ρ)
    (herror : ∀ k : ℕ, 1 ≤ k → |q k - δ| ≤ C * (k : ℝ) ^ (-ρ)) :
    Tendsto q atTop (𝓝 δ) := by
  have hlim : Tendsto (fun k : ℕ => C * (k : ℝ) ^ (-ρ)) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using
      ((tendsto_rpow_neg_atTop hρ).comp tendsto_natCast_atTop_atTop).const_mul C
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [Real.norm_eq_abs]
  exact squeeze_zero' (.of_forall fun _ => abs_nonneg _)
    ((eventually_ge_atTop 1).mono herror) hlim

/-- Proved. Summing the recurrence (4.7) gives the variance at every distance. -/
theorem variance_eq_sum (hzero : V 0 = 0)
    (hstep : ∀ k : ℕ, 1 ≤ k → V k - V (k - 1) = d ^ 2 + 2 * q k) (m : ℕ) :
    V m = ∑ i ∈ range m, (d ^ 2 + 2 * q (i + 1)) := by
  calc
    V m = ∑ i ∈ range m, (V (i + 1) - V i) := by rw [sum_range_sub, hzero, sub_zero]
    _ = _ := sum_congr rfl fun i _ => by
      simpa only [Nat.add_sub_cancel] using hstep (i + 1) (Nat.succ_pos i)

/-- Proved. Cesàro convergence requires only convergence of the masses. -/
theorem tendsto_variance_div (hzero : V 0 = 0)
    (hstep : ∀ k : ℕ, 1 ≤ k → V k - V (k - 1) = d ^ 2 + 2 * q k)
    (hq : Tendsto q atTop (𝓝 δ)) :
    Tendsto (fun m : ℕ => V m / (m : ℝ)) atTop (𝓝 (d ^ 2 + 2 * δ)) := by
  have hi : Tendsto (fun i : ℕ => d ^ 2 + 2 * q (i + 1)) atTop (𝓝 (d ^ 2 + 2 * δ)) :=
    tendsto_const_nhds.add ((hq.comp (tendsto_add_atTop_nat 1)).const_mul 2)
  refine hi.cesaro.congr' (.of_forall fun m => ?_)
  simp only [variance_eq_sum hzero hstep m, div_eq_inv_mul]

private lemma rpow_neg_eq_div {y : ℝ} (hy : 0 < y) (ρ : ℝ) :
    y ^ (-ρ) = y ^ (1 - ρ) / y := by
  rw [← Real.rpow_sub_one hy.ne', sub_right_comm, sub_self, zero_sub]

/-- Proved. Bernoulli's inequality bounds each summand by an increment of
the power function with exponent `1 - ρ`, divided by `1 - ρ`. -/
theorem sum_rpow_neg_le (hρ : 0 < ρ) (hρ' : ρ < 1) (m : ℕ) :
    (∑ i ∈ range m, ((i + 1 : ℕ) : ℝ) ^ (-ρ)) ≤ (m : ℝ) ^ (1 - ρ) / (1 - ρ) := by
  have ha := sub_pos.mpr hρ'
  apply (le_div_iff₀ ha).mpr
  rw [mul_comm, mul_sum]
  calc
    _ ≤ ∑ i ∈ range m, (((i + 1 : ℕ) : ℝ) ^ (1 - ρ) - (i : ℝ) ^ (1 - ρ)) := by
      refine sum_le_sum fun i _ => ?_
      let y : ℝ := ↑(i + 1)
      have hy : 0 < y := Nat.cast_pos.mpr (Nat.succ_pos i)
      have hs : -1 ≤ -1 / y := by
        rw [le_div_iff₀ hy]
        simp [y]
      have hb := rpow_one_add_le_one_add_mul_self hs ha.le (sub_le_self 1 hρ.le)
      have hxy : 1 + -1 / y = (i : ℝ) / y := by
        nth_rw 1 [← div_self hy.ne']
        rw [← add_div]
        simp [y]
      rw [hxy, Real.div_rpow (Nat.cast_nonneg i) hy.le] at hb
      have hv := (div_le_iff₀ (Real.rpow_pos_of_pos hy _)).mp hb
      change (1 - ρ) * y ^ (-ρ) ≤ y ^ (1 - ρ) - (i : ℝ) ^ (1 - ρ)
      rw [rpow_neg_eq_div hy]
      simp only [div_eq_mul_inv] at hv ⊢
      linarith only [hv]
    _ = _ := by
      rw [sum_range_sub (fun i : ℕ => (i : ℝ) ^ (1 - ρ))]
      simp [Real.zero_rpow ha.ne']

/-- Conditional quantitative bound on p. 134, with the constant displayed.
The exponent on p. 133 lies in `(0, 1/4)`. This estimate holds up to `ρ < 1`. -/
theorem variance_rate_error (hC : 0 < C) (hρ : 0 < ρ) (hρ' : ρ < 1)
    (hzero : V 0 = 0)
    (hstep : ∀ k : ℕ, 1 ≤ k → V k - V (k - 1) = d ^ 2 + 2 * q k)
    (herror : ∀ k : ℕ, 1 ≤ k → |q k - δ| ≤ C * (k : ℝ) ^ (-ρ))
    (m : ℕ) (hm : 1 ≤ m) :
    |V m / (m : ℝ) - (d ^ 2 + 2 * δ)| ≤ 2 * C / (1 - ρ) * (m : ℝ) ^ (-ρ) := by
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hsum : V m - (m : ℝ) * (d ^ 2 + 2 * δ) = 2 * ∑ i ∈ range m, (q (i + 1) - δ) := by
    rw [variance_eq_sum hzero hstep, sum_add_distrib, ← mul_sum, sum_sub_distrib]
    simp only [sum_const, card_range, nsmul_eq_mul]
    ring
  have herr : |∑ i ∈ range m, (q (i + 1) - δ)| ≤ C * ((m : ℝ) ^ (1 - ρ) / (1 - ρ)) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    apply le_trans _ (mul_le_mul_of_nonneg_left (sum_rpow_neg_le hρ hρ' m) hC.le)
    rw [mul_sum]
    exact sum_le_sum fun i _ => herror (i + 1) (Nat.succ_pos i)
  rw [div_sub' hm'.ne', hsum, abs_div, abs_mul, abs_of_pos hm', abs_of_pos zero_lt_two]
  calc
    _ ≤ 2 * (C * ((m : ℝ) ^ (1 - ρ) / (1 - ρ))) / (m : ℝ) := by gcongr
    _ = _ := by
      rw [rpow_neg_eq_div hm']
      ring

/-- Conditional LPP conclusion of §11.2. The variance rate is strictly above
the squared slope, and the variance eventually has a positive linear lower bound. -/
theorem variance_rate (hc : 0 < c) (hC : 0 < C) (hρ : 0 < ρ)
    (hzero : V 0 = 0)
    (hstep : ∀ k : ℕ, 1 ≤ k → V k - V (k - 1) = d ^ 2 + 2 * q k)
    (hlower : ∀ k : ℕ, 1 ≤ k → c / Real.log (2 + (k : ℝ)) ^ 18 ≤ q k)
    (herror : ∀ k : ℕ, 1 ≤ k → |q k - δ| ≤ C * (k : ℝ) ^ (-ρ)) :
    0 < δ ∧ d ^ 2 < d ^ 2 + 2 * δ ∧
      Tendsto (fun m : ℕ => V m / (m : ℝ)) atTop (𝓝 (d ^ 2 + 2 * δ)) ∧
      ∀ᶠ m : ℕ in atTop, δ * (m : ℝ) ≤ V m := by
  obtain ⟨ε, hε, hb⟩ := exists_uniform_delta_lower hc hC hρ
  have hδ := hε.trans_le (hb q δ hlower herror)
  have hlim := tendsto_variance_div hzero hstep (tendsto_mass hρ herror)
  refine ⟨hδ, by linarith, hlim, ?_⟩
  have hlt : δ < d ^ 2 + 2 * δ := by linarith [sq_nonneg d]
  filter_upwards [eventually_gt_atTop 0, hlim.eventually_const_le hlt] with m hm h
  exact (le_div_iff₀ (Nat.cast_pos.mpr hm)).mp h

end LPP.Variance
