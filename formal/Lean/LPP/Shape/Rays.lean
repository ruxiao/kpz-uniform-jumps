module

public import LPP.Shape.Expectation
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Simultaneous convergence on rays

This module isolates the implication from the concentration bound of §3.1,
p. 30. The proof of that bound is assembled in `LPP.Shape.Concentration`.
The first Borel–Cantelli lemma gives one full-measure event for all
starting points and all nonnegative integer directions. On that event
we can also squeeze varying endpoints between two multiples of an
interior integer direction.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal

noncomputable section

namespace LPP.Shape

/-- The two-sided estimate on p. 30. The layer difference is the number
of distinct layers carrying departure weights. -/
def Concentration (μ : Measure ℝ) [IsProbabilityMeasure μ] : Prop :=
  ∀ {x y : Site} (h : x ≤ y), layer x < layer y → ∀ t : ℝ, 0 < t →
    iid μ {ω | t < |passage ω h - meanPassage μ h|} ≤
      ENNReal.ofReal (2 * Real.exp (-2 * t ^ 2 / ((layer y - layer x : ℤ) : ℝ)))

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {u v : Site}

/-- The score from `x` with displacement `u`. -/
def score (ω : Site → ℝ) (x : Site) (hu : 0 ≤ u) : ℝ :=
  passage ω (le_add_of_nonneg_right hu : x ≤ x + u)

/-- The event on which the limits hold simultaneously, including at zero. -/
def RayLimits (μ : Measure ℝ) [IsProbabilityMeasure μ] (ω : Site → ℝ) : Prop :=
  ∀ (x u : Site) (hu : 0 ≤ u),
    Tendsto (fun n : ℕ ↦ score ω x (nsmul_nonneg hu n) / n) atTop (𝓝 (g μ hu))

private theorem layer_diff (x u : Site) (n : ℕ) :
    ((layer (x + n • u) - layer x : ℤ) : ℝ) = (n : ℝ) * layer u := by
  simp [layer, nsmul_eq_mul]
  ring

private theorem ae_eventually_centered (hc : Concentration μ) (x : Site)
    (hu : 0 ≤ u) (hp : 0 < layer u) {ε : ℝ} (he : 0 < ε) :
    ∀ᵐ ω ∂iid μ, ∀ᶠ n : ℕ in atTop,
      |(score ω x (nsmul_nonneg hu n) -
        meanPassage μ (le_add_of_nonneg_right (nsmul_nonneg hu n) : x ≤ x + n • u)) / n| ≤ ε := by
  let h (n : ℕ) : x ≤ x + n • u := le_add_of_nonneg_right (nsmul_nonneg hu n)
  let s (n : ℕ) := {ω | ε < |(passage ω (h n) - meanPassage μ (h n)) / n|}
  let c : ℝ := -2 * ε ^ 2 / layer u
  have hu' : 0 < (layer u : ℝ) := by exact_mod_cast hp
  have hneg : c < 0 := div_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (by norm_num) (sq_pos_of_pos he)) hu'
  have hs : (∑' n : ℕ, iid μ (s n)) ≠ ∞ := by
    have hsum := ((Real.summable_exp_nat_mul_iff.mpr hneg).mul_left 2).tsum_ofReal_lt_top
    refine ne_top_of_le_ne_top hsum.ne (tsum_le_tsum fun n ↦ ?_)
    rcases n.eq_zero_or_pos with rfl | hn
    · simp [s, he.not_gt]
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hxy : layer x < layer (x + n • u) := by
      have ht : (0 : ℝ) < ((layer (x + n • u) - layer x : ℤ) : ℝ) := by
        rw [layer_diff]
        exact mul_pos hn' hu'
      exact sub_pos.mp (Int.cast_pos.mp ht)
    refine (measure_mono ?_).trans ((hc (h n) hxy (ε * n) (mul_pos he hn')).trans_eq ?_)
    · intro ω hω
      change ε < |(passage ω (h n) - meanPassage μ (h n)) / n| at hω
      rwa [abs_div, abs_of_pos hn', lt_div_iff₀ hn'] at hω
    · rw [layer_diff]
      have e : -2 * (ε * n) ^ 2 / ((n : ℝ) * layer u) = (n : ℝ) * c := by
        unfold c
        field_simp
      rw [e]
  exact (ae_eventually_notMem hs).mono fun _ hω ↦ hω.mono fun _ hn ↦ not_lt.mp hn

theorem ae_ray (hμ : ConditionB μ) (hc : Concentration μ) (x : Site) (hu : 0 ≤ u) :
    ∀ᵐ ω ∂iid μ, Tendsto (fun n : ℕ ↦ score ω x (nsmul_nonneg hu n) / n)
      atTop (𝓝 (g μ hu)) := by
  by_cases hp : 0 < layer u
  · have h := ae_all_iff.mpr fun k : ℕ ↦
      ae_eventually_centered hc x hu hp (show (0 : ℝ) < 1 / (k + 1) by positivity)
    filter_upwards [h] with ω hω
    have ht : Tendsto (fun n : ℕ ↦
        (score ω x (nsmul_nonneg hu n) -
          meanPassage μ (le_add_of_nonneg_right (nsmul_nonneg hu n) : x ≤ x + n • u)) / n)
        atTop (𝓝 0) := by
      refine Metric.tendsto_nhds.mpr fun ε he ↦ ?_
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt he
      filter_upwards [hω k] with n hn
      rw [Real.dist_eq, sub_zero]
      exact hn.trans_lt hk
    simpa only [meanPassage, sub_div, sub_add_cancel, zero_add] using
      ht.add (expected_tendsto_from hμ hu x)
  · have hzero : u = 0 := by
      simp only [layer, Prod.le_def, Prod.fst_zero, Prod.snd_zero] at hp hu
      ext <;> simp only [Prod.fst_zero, Prod.snd_zero] <;> omega
    subst u
    simp [score, shape_zero hμ]

/-- Countable intersection over starts and displacements. The countable
sequence of error tolerances is taken inside `ae_ray`. -/
theorem ae_rayLimits (hμ : ConditionB μ) (hc : Concentration μ) :
    ∀ᵐ ω ∂iid μ, RayLimits μ ω := by
  refine ae_all_iff.mpr fun x ↦ ae_all_iff.mpr fun u ↦ ?_
  by_cases hu : 0 ≤ u
  · exact (ae_ray hμ hc x hu).mono fun _ h _ ↦ h
  · exact ae_of_all _ fun _ h ↦ (hu h).elim

section Squeeze

variable {ω : Site → ℝ} {a : ℝ}

theorem score_mono (hw : ∀ y, ω y ∈ Set.Icc (0 : ℝ) 1) (x : Site)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u ≤ v) : score ω x hu ≤ score ω x hv := by
  have h : x + u ≤ x + v := add_le_add (le_refl x) huv
  exact (le_add_of_nonneg_right (passage_mem_Icc hw h).1).trans
    (passage_superadditive ω (le_add_of_nonneg_right hu) h)

/-- If `k n / n → a > 0`, the same ray at times `k n` has limit `a g(u)`
after normalization by `n`. -/
theorem RayLimits.rescale (h : RayLimits μ ω) (x : Site) (hu : 0 ≤ u)
    (ha : 0 < a) {k : ℕ → ℕ} (hk : Tendsto (fun n ↦ (k n : ℝ) / n) atTop (𝓝 a)) :
    Tendsto (fun n : ℕ ↦ score ω x (nsmul_nonneg hu (k n)) / n)
      atTop (𝓝 (a * g μ hu)) := by
  have hkt : Tendsto k atTop atTop := by
    refine (tendsto_natCast_atTop_iff (R := ℝ)).mp ?_
    refine (hk.pos_mul_atTop ha tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_ne_atTop (0 : ℕ)] with n hn
    exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hn)
  refine (hk.mul ((h x u hu).comp hkt)).congr' ?_
  filter_upwards [hkt.eventually (eventually_ne_atTop 0)] with n hn
  simp only [Function.comp_apply]
  field_simp [Nat.cast_ne_zero.mpr hn]

private theorem bracket_coordinate {b : ℤ} (hb : 0 < b)
    (w : ℕ → ℤ) (hw : ∀ n, 0 ≤ w n)
    (ht : Tendsto (fun n ↦ (w n : ℝ) / n) atTop (𝓝 (a * b))) :
    ∃ k : ℕ → ℕ, (∀ n, (k n : ℤ) * b ≤ w n) ∧
      (∀ n, w n ≤ ((k n + 1 : ℕ) : ℤ) * b) ∧
      Tendsto (fun n ↦ (k n : ℝ) / n) atTop (𝓝 a) := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  let f (n : ℕ) := (w n : ℝ) / b
  let k (n : ℕ) := ⌊f n⌋₊
  have hlo (n) : (k n : ℝ) ≤ f n :=
    Nat.floor_le (div_nonneg (by exact_mod_cast hw n) hb'.le)
  have hhi (n) : f n < (k n : ℝ) + 1 := Nat.lt_floor_add_one _
  refine ⟨k, ?_, ?_, ?_⟩
  · intro n
    exact_mod_cast (le_div_iff₀ hb').mp (hlo n)
  · intro n
    exact_mod_cast (div_le_iff₀ hb').mp (hhi n).le
  · have ht' : Tendsto (fun n : ℕ ↦ f n / n) atTop (𝓝 a) := by
      have hdiv := ht.div_const (b : ℝ)
      rw [mul_div_cancel_right₀ _ hb'.ne'] at hdiv
      exact hdiv.congr fun n ↦ div_right_comm _ _ _
    have hlow := ht'.sub (tendsto_const_nhds (x := (1 : ℝ)).div_atTop
      tendsto_natCast_atTop_atTop)
    rw [sub_zero] at hlow
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow ht' ?_ ?_
    · intro n
      simp only [← sub_div]
      exact div_le_div_of_nonneg_right (by linarith only [hhi n]) (Nat.cast_nonneg n)
    · exact fun n ↦ div_le_div_of_nonneg_right (hlo n) (Nat.cast_nonneg n)

/-- Squeeze a varying displacement between two integer multiples of `u`.
The limiting vector may be any positive real multiple of an interior
integer vector. The coordinates need not be rounded in a prescribed way. -/
theorem RayLimits.interior (h : RayLimits μ ω) (hw : ∀ y, ω y ∈ Set.Icc (0 : ℝ) 1)
    (x : Site) (h₁ : 0 < u.1) (h₂ : 0 < u.2) (ha : 0 < a)
    (v : ℕ → Site) (hv : ∀ n, 0 ≤ v n)
    (ht₁ : Tendsto (fun n ↦ ((v n).1 : ℝ) / n) atTop (𝓝 (a * u.1)))
    (ht₂ : Tendsto (fun n ↦ ((v n).2 : ℝ) / n) atTop (𝓝 (a * u.2))) :
    Tendsto (fun n : ℕ ↦ score ω x (hv n) / n)
      atTop (𝓝 (a * g μ (show 0 ≤ u from ⟨h₁.le, h₂.le⟩))) := by
  have hu : 0 ≤ u := ⟨h₁.le, h₂.le⟩
  obtain ⟨p, pl, pr, hp⟩ := bracket_coordinate h₁ (fun n ↦ (v n).1) (fun n ↦ (hv n).1) ht₁
  obtain ⟨q, ql, qr, hq⟩ := bracket_coordinate h₂ (fun n ↦ (v n).2) (fun n ↦ (hv n).2) ht₂
  let l (n : ℕ) := min (p n) (q n)
  let r (n : ℕ) := max (p n) (q n) + 1
  have hl : Tendsto (fun n : ℕ ↦ (l n : ℝ) / n) atTop (𝓝 a) := by
    simpa only [l, Nat.cast_min, min_div_div_right (Nat.cast_nonneg _), min_self] using hp.min hq
  have hr : Tendsto (fun n : ℕ ↦ (r n : ℝ) / n) atTop (𝓝 a) := by
    have hmax := (hp.max hq).add
      (tendsto_const_nhds (x := (1 : ℝ)).div_atTop tendsto_natCast_atTop_atTop)
    simpa only [r, Nat.cast_add, Nat.cast_one, Nat.cast_max, add_div,
      max_div_div_right (Nat.cast_nonneg _), max_self, add_zero] using hmax
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (h.rescale x hu ha hl) (h.rescale x hu ha hr) ?_ ?_
  · intro n
    refine div_le_div_of_nonneg_right (score_mono hw _ _ _ ?_) (Nat.cast_nonneg _)
    refine ⟨?_, ?_⟩
    · change (l n : ℤ) * u.1 ≤ (v n).1
      exact (mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr (min_le_left _ _)) h₁.le).trans (pl n)
    · change (l n : ℤ) * u.2 ≤ (v n).2
      exact (mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr (min_le_right _ _)) h₂.le).trans (ql n)
  · intro n
    refine div_le_div_of_nonneg_right (score_mono hw _ _ _ ?_) (Nat.cast_nonneg _)
    refine ⟨?_, ?_⟩
    · change (v n).1 ≤ (r n : ℤ) * u.1
      exact (pr n).trans (mul_le_mul_of_nonneg_right
        (Int.ofNat_le.mpr (Nat.succ_le_succ (le_max_left _ _))) h₁.le)
    · change (v n).2 ≤ (r n : ℤ) * u.2
      exact (qr n).trans (mul_le_mul_of_nonneg_right
        (Int.ofNat_le.mpr (Nat.succ_le_succ (le_max_right _ _))) h₂.le)

end Squeeze

/-- All interior rational slopes and all approximating sequences share
one event of probability one. The choice of sequence can depend on the
weights since the comparison on this event is deterministic. -/
theorem ae_interior (hμ : ConditionB μ) (hc : Concentration μ) :
    ∀ᵐ ω ∂iid μ, ∀ (x u : Site) (h₁ : 0 < u.1) (h₂ : 0 < u.2)
      (a : ℝ), 0 < a → ∀ (v : ℕ → Site) (hv : ∀ n, 0 ≤ v n),
      Tendsto (fun n ↦ ((v n).1 : ℝ) / n) atTop (𝓝 (a * u.1)) →
      Tendsto (fun n ↦ ((v n).2 : ℝ) / n) atTop (𝓝 (a * u.2)) →
      Tendsto (fun n : ℕ ↦ score ω x (hv n) / n)
        atTop (𝓝 (a * g μ (show 0 ≤ u from ⟨h₁.le, h₂.le⟩))) := by
  filter_upwards [ae_rayLimits hμ hc, hμ.ae_weights] with ω h hw
  exact fun x _ h₁ h₂ _ ha ↦ h.interior hw x h₁ h₂ ha

end LPP.Shape
