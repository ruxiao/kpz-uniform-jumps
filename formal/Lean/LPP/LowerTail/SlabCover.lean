module

public import LPP.LowerTail.SlabTest

/-! # Covering the starting interval in (3.18), pp. 43–44

The single-window test bound implies the estimate for every finite window of starts.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace LPP.LowerTail

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p q V D z : ℝ} {m : ℤ} {W : ℕ}

/-- Cover starts from zero through `N` with `K` translates of one window. -/
theorem freeStartMax_cover_mul (p q : ℝ) (hm : 0 < m) (Z : ℝ)
    {N K : ℕ} (hW : 0 < W) (hN : N < K * W) :
    (iid μ).real {ω | Z < freeStartMax p q hm N ω} ≤
      K * (iid μ).real {ω | Z < freeStartMax p q hm W ω} := by
  let d (k : ℕ) : Site := (↑(k * W), 0)
  let F (k : ℕ) := slabTest p q hm W Z (d k)
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le (Finset.range K) F).trans ?_)
  · intro ω hω
    obtain ⟨i, hi, hv⟩ := freeStartMax_attained p q hm N ω
    let k := i / W
    have hk : k < K := (Nat.div_lt_iff_lt_mul hW).mpr (hi.trans_lt hN)
    refine mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr hk, ?_⟩
    change Z < freeStartMax p q hm W (translate (d k) ω)
    refine lt_of_lt_of_le ?_ (freeScore_le_freeStartMax p q hm (Nat.mod_lt i hW).le _)
    have ht : translate (↑(i % W), 0) (translate (d k) ω) = translate (i, 0) ω := by
      have hi' : i % W + k * W = i := by
        simpa only [k, Nat.mul_comm W] using Nat.mod_add_div i W
      have ha : ((↑(i % W), 0) : Site) + d k = ((i : ℤ), 0) := by
        ext <;> simp [d]
        omega
      funext v
      simp only [translate, add_assoc, ha]
    rw [ht, ← hv]
    exact hω
  · simp [F, slabTest_law]

/-- Choosing `K = ⌊z / D⌋₊` for `z ≥ 2D` gives the two terms of (3.18). -/
theorem freeStartMax_cover_scale (hm : 0 < m) (hW : 0 < W) (hD : 1 ≤ D) (hz : 1 ≤ z)
    (htest : ∀ K : ℕ, 0 < K → (K : ℝ) * D ≤ z →
      (K : ℝ) * (iid μ).real {ω | z * V < freeStartMax p q hm (K * W) ω} ≤ 2)
    (N : ℕ) :
    (iid μ).real {ω | z * V < freeStartMax p q hm N ω} ≤
      (8 * D ^ 2) * (1 / z + ((N : ℝ) + 1) / (z ^ 2 * W)) := by
  have hD' : 0 < D := zero_lt_one.trans_le hD
  have hz' : 0 < z := zero_lt_one.trans_le hz
  have hg : 4 * D ≤ 8 * D ^ 2 := by nlinarith
  by_cases hzD : 2 * D ≤ z
  · let K : ℕ := ⌊z / D⌋₊
    have h₁ : (K : ℝ) * D ≤ z :=
      (le_div_iff₀ hD').mp (Nat.floor_le (div_nonneg hz'.le hD'.le))
    have h₂ : z < ((K : ℝ) + 1) * D :=
      (div_lt_iff₀ hD').mp (Nat.lt_floor_add_one (z / D))
    have hK : z ≤ 2 * K * D := by linarith only [h₂, hzD]
    have hk : 0 < K := by
      by_contra! hk
      have hK0 : K = 0 := by omega
      rw [hK0, Nat.cast_zero] at hK
      linarith
    have hk' : 0 < (K : ℝ) := by exact_mod_cast hk
    have hw := Nat.mul_pos hk hW
    have hN : N < (N / (K * W) + 1) * (K * W) :=
      (Nat.div_lt_iff_lt_mul hw).mp (Nat.lt_succ_self _)
    have hcount : (↑(N / (K * W)) : ℝ) ≤ N / ((K : ℝ) * W) := by
      apply (le_div_iff₀ (by positivity)).mpr
      exact_mod_cast Nat.div_mul_le_self N (K * W)
    have hp : (iid μ).real {ω | z * V < freeStartMax p q hm (K * W) ω} ≤ 2 / K := by
      rw [le_div_iff₀ hk', mul_comm]
      exact htest K hk h₁
    have ha : 2 / (K : ℝ) ≤ 8 * D ^ 2 / z := by
      rw [div_le_div_iff₀ hk' hz']
      linarith only [hK, mul_le_mul_of_nonneg_left hg hk'.le]
    have hb : 2 / (K : ℝ) ^ 2 ≤ 8 * D ^ 2 / z ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [pow_le_pow_left₀ hz'.le hK 2]
    refine (freeStartMax_cover_mul p q hm (z * V) hw hN).trans ?_
    rw [Nat.cast_add, Nat.cast_one]
    calc
      _ ≤ ((N : ℝ) / (K * W) + 1) * (2 / K) :=
        mul_le_mul (add_le_add hcount le_rfl) hp measureReal_nonneg (by positivity)
      _ = 2 / (K : ℝ) + (2 / (K : ℝ) ^ 2) * (N / W) := by
        simp only [div_eq_mul_inv, mul_inv_rev, pow_two]
        ring
      _ ≤ 8 * D ^ 2 / z + (8 * D ^ 2 / z ^ 2) * (((N : ℝ) + 1) / W) :=
        add_le_add ha (mul_le_mul hb
          (div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (Nat.cast_nonneg _))
          (by positivity) (by positivity))
      _ = _ := by
        simp only [div_eq_mul_inv, mul_inv_rev, pow_two]
        ring
  · have hu : 1 ≤ 8 * D ^ 2 * (1 / z) := by
      rw [← mul_div_assoc, mul_one, le_div_iff₀ hz']
      linarith
    exact measureReal_le_one.trans (hu.trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)))

theorem slabTest_cover_scale (hm : 0 < m) (hW : 0 < W) (hD : 1 ≤ D) (hz : 1 ≤ z)
    (htest : ∀ K : ℕ, 0 < K → (K : ℝ) * D ≤ z →
      (K : ℝ) * (iid μ).real {ω | z * V < freeStartMax p q hm (K * W) ω} ≤ 2)
    (N : ℕ) (d : Site) :
    (iid μ).real (slabTest p q hm N (z * V) d) ≤
      (8 * D ^ 2) * (1 / z + ((N : ℝ) + 1) / (z ^ 2 * W)) := by
  rw [slabTest_law]
  exact freeStartMax_cover_scale hm hW hD hz htest N

end LPP.LowerTail
