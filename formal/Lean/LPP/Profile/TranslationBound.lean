module

public import LPP.Profile.TranslationBasic
public import LPP.Profile.Moment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Bounds along a single segment of the translation, p. 53 -/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped NNReal Interval

namespace LPP.Profile

theorem segment_monotone (h : Row) (x : ℤ) (a : ℝ) :
    Monotone (segment h x a) := by
  intro z y hzy k
  by_cases hk : k = x
  · simpa [hk] using hzy
  simp [segment, hk]

theorem segment_Qs_monotone (w : ℕ → Row) (h : Row) (s : ℕ) (x j : ℤ) (a : ℝ) :
    Monotone (fun z => Qs w s (segment h x a z) j) :=
  fun _ _ hzy => Qs_mono w s (segment_monotone h x a hzy) j

theorem segment_Qs_lipschitz (w : ℕ → Row) (h : Row) (s : ℕ) (x j : ℤ) (a : ℝ) :
    LipschitzWith 1 (fun z => Qs w s (segment h x a z) j) := by
  have hm (z y : ℝ) :
      Qs w s (segment h x a z) j ≤ Qs w s (segment h x a y) j + |z - y| := by
    have hs : segment h x a z ≤ fun i => segment h x a y i + |z - y| := by
      intro i
      by_cases hi : i = x
      · subst i
        simp only [segment_at]
        linarith only [le_abs_self (z - y)]
      simp [segment, hi]
    have hh := Qs_mono w s hs j
    rwa [Qs_add_const] at hh
  apply LipschitzWith.of_dist_le_mul
  intro z y
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul, abs_le]
  have h := hm y z
  rw [abs_sub_comm] at h
  constructor <;> linarith only [h, hm z y]

/-- Only initial heights in the cone of the specified output need bounds. -/
theorem abs_Qs_le (w : ℕ → Row) (s : ℕ) (h : Row) (j : ℤ)
    (hw : ∀ n < s, ∀ i, |w n i| ≤ 1) {b : ℝ}
    (hh : ∀ i ∈ Icc (j - s) j, |h i| ≤ b) : |Qs w s h j| ≤ b + s := by
  induction s generalizing j with
  | zero => simpa using hh j (by simp)
  | succ s ih =>
    have hw' : ∀ n < s, ∀ i, |w n i| ≤ 1 := fun n hn => hw n (by omega)
    have h₁ := ih (j - 1) hw' (fun i hi => hh i (by rw [mem_Icc] at hi ⊢; omega))
    have h₂ := ih j hw' (fun i hi => hh i (by rw [mem_Icc] at hi ⊢; omega))
    have hb : |max (Qs w s h (j - 1)) (Qs w s h j)| ≤ b + s := by
      rcases le_total (Qs w s h (j - 1)) (Qs w s h j) with he | he
      · rwa [max_eq_right he]
      · rwa [max_eq_left he]
    rw [Qs_succ, update, Nat.cast_succ]
    exact (abs_add_le _ _).trans ((add_le_add (hw s (by omega) j) hb).trans_eq (by ring))

variable {ι : Type*} [Fintype ι]

/-- Backward cones of the test, enlarged by one station for the translation,
together with the two endpoints of the moving coordinate. -/
def segmentCone (s : ℕ) (x : ℤ) (i : ι → ℤ) : Finset ℤ :=
  insert x (insert (x + 1) (Finset.univ.biUnion fun k => Finset.Icc (i k - s) (i k + 1)))

theorem abs_segment_le (h : Row) (s : ℕ) (x : ℤ) (i : ι → ℤ) (a : ℝ)
    {z : ℝ} (hz : z ∈ [[h x, h (x + 1) + a]]) (k : ι) (l : ℤ)
    (hl : l ∈ Icc (i k - s) (i k)) :
    |segment h x a z l| ≤ rowMax (segmentCone s x i) h + |a| := by
  have hm (r : ℤ) (hr : r ∈ Icc (i k - s) (i k + 1)) : r ∈ segmentCone s x i :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, Finset.mem_Icc.mpr hr⟩))
  rw [mem_Icc] at hl
  rcases lt_trichotomy l x with hlt | rfl | hgt
  · rw [segment_left hlt]
    exact (abs_add_le _ _).trans
      (add_le_add (le_rowMax (hm _ (mem_Icc.mpr (by omega))) h) le_rfl)
  · rw [segment_at]
    have h₁ : |h l| ≤ rowMax (segmentCone s l i) h + |a| :=
      (le_rowMax (by simp [segmentCone]) h).trans (le_add_of_nonneg_right (abs_nonneg _))
    have h₂ : |h (l+1) + a| ≤ rowMax (segmentCone s l i) h + |a| :=
      (abs_add_le _ _).trans (add_le_add (le_rowMax (by simp [segmentCone]) h) le_rfl)
    rw [abs_le] at h₁ h₂ ⊢
    rcases mem_uIcc.mp hz with h | h
    · exact ⟨h₁.1.trans h.1, h.2.trans h₂.2⟩
    · exact ⟨h₂.1.trans h.1, h.2.trans h₁.2⟩
  · rw [segment_right hgt]
    exact (le_rowMax (hm _ (mem_Icc.mpr (by omega))) h).trans
      (le_add_of_nonneg_right (abs_nonneg _))


theorem abs_test_of_bound {T : (ι → ℝ) → ℝ} {L : ℝ≥0} (ht : LipschitzWith L T)
    {b : ℝ} (hb : 0 ≤ b) {u : ι → ℝ} (hu : ∀ k, |u k| ≤ b) :
    |T u| ≤ |T 0| + L * b := by
  have h := ht.dist_le_mul u 0
  rw [Real.dist_eq, dist_zero_right] at h
  have hn := (pi_norm_le_iff_of_nonneg hb).mpr
    (show ∀ k, ‖u k‖ ≤ b by simpa only [Real.norm_eq_abs] using hu)
  have h₁ := abs_sub_le (T u) (T 0) 0
  rw [sub_zero, sub_zero] at h₁
  exact h₁.trans ((add_le_add (h.trans (mul_le_mul_of_nonneg_left hn L.coe_nonneg)) le_rfl).trans_eq
    (add_comm ..))

theorem abs_segmentIntegral_le (w : ℕ → Row) (h : Row) (j : ℤ) (s : ℕ) (x : ℤ) (a : ℝ)
    (hw : ∀ n < s, ∀ l, |w n l| ≤ 1) (i : ι → ℤ)
    {T : (ι → ℝ) → ℝ} {L : ℝ≥0} (ht : LipschitzWith L T) :
    |segmentIntegral w h j s x a (fun f => T (fun k => f (i k)))| ≤
      (|T 0| + L * (rowMax (segmentCone s x i) h + |a| + s)) *
      (2 * rowMax (segmentCone s x i) h + |a|) := by
  have hr := rowMax_nonneg (segmentCone s x i) h
  have hf (z : ℝ) (hz : z ∈ [[h x, h (x + 1) + a]]) :
      |T (fun k => Qs w s (segment h x a z) (i k))| ≤
      |T 0| + L * (rowMax (segmentCone s x i) h + |a| + s) :=
    abs_test_of_bound ht (by positivity) (fun k =>
      abs_Qs_le w s _ _ hw (abs_segment_le h s x i a hz k))
  have hl := abs_lineIntegral_le (segment_Qs_lipschitz w h s x j a) hf
  rw [NNReal.coe_one, mul_one] at hl
  refine hl.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hx : |h x| ≤ rowMax (segmentCone s x i) h := le_rowMax (by simp [segmentCone]) h
  have hx' : |h (x + 1)| ≤ rowMax (segmentCone s x i) h := le_rowMax (by simp [segmentCone]) h
  linarith only [abs_sub (h (x + 1) + a) (h x), abs_add_le (h (x + 1)) a, hx, hx']

end LPP.Profile
