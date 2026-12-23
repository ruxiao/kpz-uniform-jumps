module

public import LPP.LowerTail.ScaleBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Choosing a dyadic height at a given level, p. 50

Take the first power of two whose normalized cost is at most the target.
The linear growth bound on the width ensures existence. The short-height
comparison at the preceding power prevents too large a drop.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace LPP.Directional
open LowerTail

private theorem first_dyadic_level {f : ℕ → ℝ} {s C K : ℝ} (hs : 0 < s)
    (h₀ : s < f 0) (hg : ∀ n : ℕ, f n ^ 2 ≤ K * 2^n)
    (hc : ∀ n, f n ≤ C * f (n+1)) :
    ∃ n : ℕ, f n ≤ s*2^n ∧ s*2^n ≤ 2*C*f n := by
  have he : ∃ n : ℕ, f n ≤ s*2^n := by
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (K/s^2) (by norm_num : (1:ℝ) < 2)
    refine ⟨n,le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity) ((hg n).trans ?_)⟩
    have h := (div_lt_iff₀ (sq_pos_of_pos hs)).mp hn
    exact (mul_le_mul_of_nonneg_right h.le (by positivity : (0:ℝ) ≤ 2^n)).trans_eq (by ring)
  let k := Nat.find he
  have hk : f k ≤ s*2^k := Nat.find_spec he
  have hk₀ : k ≠ 0 := by
    intro h
    rw [h,pow_zero,mul_one] at hk
    exact h₀.not_ge hk
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero hk₀
  have hp : s*2^n < f n := lt_of_not_ge (Nat.find_min he
    (show n < k by omega))
  refine ⟨k,hk,?_⟩
  rw [hn,pow_succ]
  linarith only [hp,hc n]

theorem exists_sublevel_height {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {p s d C H : ℝ} (hd : s < d) (hs : 0 < s)
    (hg : ∀ {m : ℤ} (hm : 0 < m), d ≤ costScale μ p hm ∧
      (width μ p hm:ℝ) ≤ C*m ∧ costScale μ p hm ≤ H * Real.sqrt (width μ p hm))
    (hc : ∀ {m r : ℤ} (hm : 0 < m) (hr : 0 < r), r ≤ m →
      costScale μ p hr ≤ C * costScale μ p hm) :
    ∃ (m : ℤ) (hm : 0 < m), costScale μ p hm / m ≤ s ∧
      s*m ≤ 2*C*costScale μ p hm := by
  let h (n : ℕ) : (0:ℤ) < 2^n := by positivity
  let f (n : ℕ) := costScale μ p (h n)
  have hf (n) : f n ^ 2 ≤ H^2*C*2^n := by
    obtain ⟨hl,hw,hu⟩ := hg (h n)
    have hp : 0 ≤ f n := (hs.trans (hd.trans_le hl)).le
    have hh := pow_le_pow_left₀ hp hu 2
    rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)] at hh
    rw [Int.cast_pow,Int.cast_ofNat] at hw
    exact hh.trans ((mul_le_mul_of_nonneg_left hw (sq_nonneg H)).trans_eq (by ring))
  have hf' (n) : f n ≤ C * f (n+1) := hc (h (n+1)) (h n)
    (by rw [pow_succ]; have := h n; omega)
  obtain ⟨n,hl,hu⟩ := first_dyadic_level hs (hd.trans_le (hg (h 0)).1) hf hf'
  refine ⟨_,h n,(div_le_iff₀ (Int.cast_pos.mpr (h n))).mpr ?_,?_⟩
  · simpa only [Int.cast_pow,Int.cast_ofNat] using hl
  · simpa only [Int.cast_pow,Int.cast_ofNat] using hu

end LPP.Directional
