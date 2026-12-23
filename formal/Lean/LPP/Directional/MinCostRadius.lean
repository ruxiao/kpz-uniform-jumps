module

public import LPP.Directional.Separated
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A common radius for free terminals from nearby starts, p. 50

Monotonicity places every intermediate terminal between the two extreme
ones. Include the starting window itself in the radius, so that the same
tail estimate will serve both horizontal boundary terms.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace LPP.Directional
open Stationary LowerTail Shape

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {ν : ProbabilityMeasure State}
  {p q p₀ p₁ c C : ℝ} {m : ℤ} {hm : 0 < m} {N : ℕ}

/-- Radius in full columns, including the lower starting interval. -/
def terminalRadius (p q : ℝ) (hm : 0 < m) (j : ℤ) (N : ℕ) (s : State) : ℝ :=
  max (N:ℝ) (max |(optColumn p q hm 0 s:ℝ) - j| |(optColumn p q hm N s:ℝ) - j|)

theorem terminalRadius_bounds {s : State}
    (h : Monotone fun i => optColumn p q hm i s) (j : ℤ) {k : ℕ}
    (hk : terminalRadius p q hm j N s ≤ (k:ℝ)) {i : ℕ} (hi : i ≤ N) :
    |(i:ℤ) - 0| ≤ (k:ℤ) ∧ |optColumn p q hm i s - j| ≤ (k:ℤ) := by
  rw [terminalRadius, max_le_iff, max_le_iff] at hk
  have h₁ : |optColumn p q hm 0 s - j| ≤ (k:ℤ) := by exact_mod_cast hk.2.1
  have h₂ : |optColumn p q hm N s - j| ≤ (k:ℤ) := by exact_mod_cast hk.2.2
  have hl : optColumn p q hm 0 s ≤ optColumn p q hm i s := h (Int.natCast_nonneg _)
  have hu : optColumn p q hm i s ≤ optColumn p q hm N s := h (by exact_mod_cast hi)
  have hn : N ≤ k := by exact_mod_cast hk.1
  simp only [abs_le] at h₁ h₂ ⊢
  omega

/-- Translate one extreme terminal and compare to the original reference
column. The distance to the translated reference costs at most K widths. -/
private theorem extreme_tail {K z : ℝ}
    (hν : RecoveringLaw (iidLaw μ) ν)
    (hw : 0 < width μ p hm)
    (ht : ∀ t : ℝ, 0 ≤ t →
      (iid μ).real {ω | t <
        |(freeTerminal p (price μ p) hm ω:ℝ) - firstMin μ p hm| / width μ p hm} ≤
        C * Real.exp (-c*t))
    (hN : (N:ℝ) ≤ K * width μ p hm) (hz : K ≤ z) :
    (ν : Measure State).real {s | z * width μ p hm <
      |(optColumn p (price μ p) hm N s:ℝ) - firstMin μ p hm|} ≤
        C * Real.exp (-c*(z-K)) := by
  let j := firstMin μ p hm
  let J := freeTerminal p (price μ p) hm
  let w := width μ p hm
  have hw' : 0 < (w:ℝ) := by exact_mod_cast hw
  let E := {ω | z-K < |(J ω:ℝ) - j| / w}
  have hmJ : Measurable fun ω => (J ω:ℝ) :=
    (measurable_of_countable fun n : ℕ => (n:ℝ)).comp (measurable_freeTerminal ..)
  have hE : MeasurableSet E := measurableSet_lt measurable_const
    (by simpa only [Real.norm_eq_abs, Pi.sub_apply] using
      ((hmJ.sub (measurable_const (a := (j:ℝ)))).norm.div_const (w:ℝ)))
  refine le_trans (measureReal_mono ?_) ((translated_weights_preserving hν N).measureReal_preimage
    hE.nullMeasurableSet |>.trans_le (ht _ (sub_nonneg.mpr hz)))
  intro s h
  let y := J (translate (N,0) (weights s))
  change z * (w:ℝ) < |((N + (y:ℤ) : ℤ):ℝ) - j| at h
  change z-K < |(y:ℝ)-j|/w
  have h₁ := abs_add_le (N:ℝ) ((y:ℝ) - j)
  rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) N), ← add_sub_assoc] at h₁
  rw [Int.cast_add,Int.cast_natCast,Int.cast_natCast] at h
  change (N:ℝ) ≤ K * w at hN
  exact (lt_div_iff₀ hw').mpr (by linarith only [h,h₁,hN])

/-- Uniform tail on the one radius controlling all starts from 0 to K widths. -/
theorem uniform_terminalRadius (hμ : ConditionB μ) (hp₀ : (∫ x, x ∂μ) < p₀)
    (hI : p₀ ≤ p₁) (K : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {ν : ProbabilityMeasure State},
      RecoveringLaw (iidLaw μ) ν → ∀ p ∈ Icc p₀ p₁, ∀ {m : ℤ} (hm : 0 < m),
      ∀ z : ℝ, 1 ≤ z →
        (ν : Measure State).real {s | z <
          terminalRadius p (price μ p) hm (firstMin μ p hm) (K * width μ p hm) s /
            width μ p hm} ≤ C * Real.exp (-c * Real.sqrt z) := by
  obtain ⟨c,C,hc,hC,ht⟩ := uniform_freeTerminal_tail hμ hp₀ hI
  refine ⟨c, max 1 (2*C) * Real.exp (c*K), hc, by positivity, ?_⟩
  intro ν hν p hp m hm z hz
  let w := width μ p hm
  let N := K * w
  have hw : 0 < w := widthAt_pos hμ (hp₀.trans_le hp.1) (hm := hm) le_rfl
  have hw' : 0 < (w:ℝ) := by exact_mod_cast hw
  have hN : (N:ℝ) = K * (w:ℝ) := Nat.cast_mul K w
  have hs : Real.sqrt z ≤ z := Real.sqrt_le_iff.mpr
    ⟨zero_le_one.trans hz, by linarith only [mul_le_mul_of_nonneg_left hz (zero_le_one.trans hz)]⟩
  rw [mul_assoc, ← Real.exp_add]
  refine le_trans (b := max 1 (2*C) * Real.exp (-c * (z - K))) ?_ ?_
  swap
  · exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left hs hc.le]))
      (by positivity)
  rcases le_total (K:ℝ) z with hk | hk
  · have hb := extreme_tail hν hw (ht p hp hm) hN.le hk
    have ha := extreme_tail hν hw (ht p hp hm) (N := 0)
      (show ((0:ℕ):ℝ) ≤ (K:ℝ) * w by simp; positivity) hk
    refine le_trans (measureReal_mono ?_ (measure_ne_top _ _))
      ((measureReal_union_le _ _).trans ((add_le_add ha hb).trans ?_))
    · intro s h
      have hd := (lt_div_iff₀ hw').mp h
      simp only [terminalRadius, Int.cast_natCast, lt_max_iff] at hd
      exact hd.resolve_left (not_lt.mpr (hN.le.trans (mul_le_mul_of_nonneg_right hk hw'.le)))
    · rw [← two_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
  · exact measureReal_le_one.trans (one_le_mul_of_one_le_of_one_le (le_max_left _ _)
      (Real.one_le_exp (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hc.le)
        (sub_nonpos.mpr hk))))

end LPP.Directional
