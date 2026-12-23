module

public import LPP.Directional.MaximalBasic
import Mathlib.Tactic.Linarith

/-!
# A maximal moment bound for increments on the integers, p. 48

First bound the maximum on a dyadic interval anchored at its left endpoint.
To treat both signs, cover the desired interval by one dyadic interval and
change the anchor to zero.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace LPP.Directional

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℤ → Ω → ℝ}
  {r B C : ℝ}

private theorem subdivision_factor (hB : 0 ≤ B) (n : ℕ) :
    5 / 4 * (8 * B * Real.sqrt n) + B * Real.sqrt n ≤
      8 * B * Real.sqrt ((↑(n * 2) : ℝ)) := by
  rw [Nat.cast_mul, Nat.cast_ofNat, Real.sqrt_mul (Nat.cast_nonneg _)]
  have ht : (11 : ℝ) / 8 ≤ Real.sqrt 2 :=
    (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  linarith only [mul_le_mul_of_nonneg_left ht (mul_nonneg hB (Real.sqrt_nonneg n))]

theorem dyadic_maximal (hr : 4 ≤ r) (hB : 0 ≤ B)
    (h : ∀ (i : ℤ) (k : ℕ), 0 < k →
      eLpNorm (X (i + k) - X i) (ENNReal.ofReal r) μ ≤ ENNReal.ofReal (B * Real.sqrt k))
    (n : ℕ) (a : ℤ) :
    eLpNorm (intervalMax X a (a + (↑(2 ^ n : ℕ) : ℤ)) a) (ENNReal.ofReal r) μ ≤
      ENNReal.ofReal (8 * B * Real.sqrt (↑(2 ^ n : ℕ) : ℝ)) := by
  have hr' : 1 ≤ ENNReal.ofReal r := by
    simpa using ENNReal.ofReal_le_ofReal (show 1 ≤ r by linarith)
  induction n generalizing a with
  | zero =>
    rw [pow_zero, Nat.cast_one, Nat.cast_one, Real.sqrt_one, mul_one]
    have hh := h a 1 one_pos
    rw [Nat.cast_one, Nat.cast_one, Real.sqrt_one, mul_one] at hh
    refine (eLpNorm_mono (intervalMax_aemeasurable h _ _ _).aestronglyMeasurable ?_).trans
      (hh.trans (ENNReal.ofReal_le_ofReal (by linarith)))
    intro ω
    rw [Real.norm_eq_abs, abs_of_nonneg (intervalMax_nonneg ..), Real.norm_eq_abs, Pi.sub_apply]
    refine Real.iSup_le (fun i => ?_) (abs_nonneg _)
    have hi := i.property
    rw [mem_Icc] at hi
    rcases (show i.val = a ∨ i.val = a + 1 by omega) with he | he
    · rw [he, sub_self, abs_zero]
      exact abs_nonneg _
    · rw [he]
  | succ n ih =>
    let l := 2 ^ n
    let b : ℤ := a + (l : ℕ)
    let f (ω) := max (intervalMax X a b a ω) (intervalMax X b (b + (l : ℕ)) b ω)
    let g := X b - X a
    have hf : eLpNorm f (ENNReal.ofReal r) μ ≤
        ENNReal.ofReal (5 / 4 * (8 * B * Real.sqrt (l : ℕ))) :=
      eLpNorm_max_le hr (ih a) (ih b)
    have hg : eLpNorm g (ENNReal.ofReal r) μ ≤ ENNReal.ofReal (B * Real.sqrt (l : ℕ)) :=
      h a l (by unfold l; positivity)
    have hgm : MemLp g (ENNReal.ofReal r) μ := hg.trans_lt ENNReal.ofReal_lt_top
    have hsum : eLpNorm (f + fun ω => ‖g ω‖) (ENNReal.ofReal r) μ ≤
        ENNReal.ofReal (8 * B * Real.sqrt (↑(l * 2 : ℕ) : ℝ)) := by
      refine (eLpNorm_add_le hr').trans ?_
      rw [eLpNorm_norm g hgm.aestronglyMeasurable]
      refine (add_le_add hf hg).trans ?_
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (subdivision_factor hB l)
    rw [pow_succ]
    refine (eLpNorm_mono_real (intervalMax_aemeasurable h _ _ _).aestronglyMeasurable ?_).trans
      hsum
    intro ω
    have he : a + (↑(2 ^ n * 2 : ℕ) : ℤ) = b + (l : ℕ) := by
      change a + (↑(l * 2 : ℕ) : ℤ) = a + (l : ℕ) + (l : ℕ)
      omega
    rw [Real.norm_eq_abs, abs_of_nonneg (intervalMax_nonneg ..), he, Pi.add_apply,
      Real.norm_eq_abs]
    exact intervalMax_split X a b (b + (l : ℕ)) ω

private theorem dyadic_cover {k : ℕ} (hk : 0 < k) :
    ∃ n : ℕ, 2 * k ≤ 2 ^ n ∧ 2 ^ n ≤ 4 * k := by
  have he : ∃ n : ℕ, 2 * k ≤ 2 ^ n := ⟨2 * k, Nat.lt_two_pow_self.le⟩
  refine ⟨Nat.find he, Nat.find_spec he, ?_⟩
  cases h : Nat.find he with
  | zero => simp; omega
  | succ j =>
    have hh := Nat.find_min he (show j < Nat.find he by omega)
    rw [pow_succ]
    omega

/-- The maximum over both positive and negative displacements. -/
def maximal (X : ℤ → Ω → ℝ) (k : ℕ) : Ω → ℝ := intervalMax X (-(k : ℤ)) k 0

omit [MeasurableSpace Ω] in
theorem le_maximal (X : ℤ → Ω → ℝ) {k : ℕ} {i : ℤ} (hi : |i| ≤ (k : ℤ)) (ω : Ω) :
    |X i ω - X 0 ω| ≤ maximal X k ω :=
  le_intervalMax X _ (abs_le.mp hi : i ∈ Icc (-(k : ℤ)) k) ω

theorem maximal_of_four_le (hr : 4 ≤ r) (hB : 0 ≤ B)
    (h : ∀ (i : ℤ) (k : ℕ), 0 < k →
      eLpNorm (X (i + k) - X i) (ENNReal.ofReal r) μ ≤ ENNReal.ofReal (B * Real.sqrt k))
    (k : ℕ) :
    eLpNorm (maximal X k) (ENNReal.ofReal r) μ ≤ ENNReal.ofReal (32 * B * Real.sqrt k) := by
  have hr' : 1 ≤ ENNReal.ofReal r := by
    simpa using ENNReal.ofReal_le_ofReal (show 1 ≤ r by linarith)
  rcases k.eq_zero_or_pos with rfl | hk
  · have hz : maximal X 0 = 0 := by
      funext ω
      refine le_antisymm (Real.iSup_le (fun i => ?_) le_rfl) (intervalMax_nonneg ..)
      have hi : i.val = 0 := by simpa using i.property
      simp [hi]
    simp [hz]
  obtain ⟨n, hl, hu⟩ := dyadic_cover hk
  let b := -(k : ℤ) + (↑(2 ^ n : ℕ) : ℤ)
  let Y := intervalMax X (-(k : ℤ)) b (-(k : ℤ))
  have hm : eLpNorm Y (ENNReal.ofReal r) μ ≤
      ENNReal.ofReal (8 * B * Real.sqrt (↑(2 ^ n : ℕ) : ℝ)) := dyadic_maximal hr hB h n _
  have hs : Real.sqrt (↑(2 ^ n : ℕ) : ℝ) ≤ 2 * Real.sqrt k := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg k)]
    exact_mod_cast (show 2 ^ n ≤ 2 ^ 2 * k by omega)
  have hsum : eLpNorm (Y + Y) (ENNReal.ofReal r) μ ≤ ENNReal.ofReal (32 * B * Real.sqrt k) := by
    refine (eLpNorm_add_le hr').trans ((add_le_add hm hm).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith only [mul_le_mul_of_nonneg_left hs hB])
  refine (eLpNorm_mono_real (intervalMax_aemeasurable h _ _ _).aestronglyMeasurable ?_).trans hsum
  intro ω
  rw [Real.norm_eq_abs, abs_of_nonneg (intervalMax_nonneg ..), Pi.add_apply]
  refine Real.iSup_le (fun i => ?_) (add_nonneg (intervalMax_nonneg ..) (intervalMax_nonneg ..))
  have hb : (k : ℤ) ≤ b := by unfold b; omega
  refine (abs_sub_le _ (X (-(k : ℤ)) ω) _).trans (add_le_add
    (le_intervalMax X _ (show i.val ∈ Icc (-(k : ℤ)) b from ⟨i.property.1, i.property.2.trans hb⟩) ω) ?_)
  rw [abs_sub_comm]
  exact le_intervalMax X _ (show 0 ∈ Icc (-(k : ℤ)) b from ⟨by omega, by omega⟩) ω

/-- The dyadic maximal inequality used for (4.3). No independence or
stationarity of the increments is required. -/
theorem maximal_moment [IsProbabilityMeasure μ] (hC : 0 ≤ C)
    (h : ∀ r : ℝ, 1 ≤ r → ∀ (i : ℤ) (k : ℕ), 0 < k →
      eLpNorm (X (i + k) - X i) (ENNReal.ofReal r) μ ≤
        ENNReal.ofReal (C * r * Real.sqrt k))
    (hr : 1 ≤ r) (k : ℕ) :
    eLpNorm (maximal X k) (ENNReal.ofReal r) μ ≤
      ENNReal.ofReal (128 * C * r * Real.sqrt k) := by
  have hs : 4 ≤ 4 * r := by linarith
  refine (eLpNorm_le_eLpNorm_of_exponent_le
    (ENNReal.ofReal_le_ofReal (show r ≤ 4 * r by linarith))).trans ?_
  refine (maximal_of_four_le hs (mul_nonneg hC (by linarith : 0 ≤ 4 * r))
    (h _ (by linarith)) k).trans_eq ?_
  congr 1
  ring

end LPP.Directional
