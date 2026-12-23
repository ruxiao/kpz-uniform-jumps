module

public import LPP.Tube.Strip
public import LPP.Tube.Iterate
public import LPP.Tube.Uniform
public import LPP.Tube.JensenSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # An exponential moment for passage across many strips, p. 47 -/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace LPP.Tube
open Shape LowerTail

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p q ν ξ δ : ℝ} {m : ℤ} {w : ℕ}

theorem strip_induction (hm : 0 < m) (hw : 0 < w) (hξ : 0 ≤ ξ) (hδ : 0 ≤ δ)
    {K B : ℝ≥0∞} (hK : 1 ≤ K)
    (hs : (∑' i : ℤ, ENNReal.ofReal (Real.exp (δ*(2-|(i:ℝ)|)))) ≤ K)
    (hb : ∀ γ, (∫⁻ ω, stripPeak hm ν γ w p q ξ (2*δ) ω ∂iid μ) ≤ B)
    (k : ℕ) (hk : 0 < k) (γ : ℝ) :
    (∫⁻ ω, stripPeak (mul_pos (Int.natCast_pos.mpr hk) hm) ν γ w p q ξ δ ω ∂iid μ)
      ≤ (K * B)^k := by
  induction k, hk using Nat.le_induction generalizing γ with
  | base =>
    have ht : (∫⁻ ω, stripPeak hm ν γ w p q ξ δ ω ∂iid μ) ≤ B := by
      refine le_trans (lintegral_mono ?_) (hb γ)
      intro ω
      refine iSup_le fun x => iSup_le fun hx => iSup_le fun y => iSup_le fun hy => ?_
      refine le_trans ?_ (le_stripPeak hm ν p q ξ (2*δ) ω hx hy)
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (add_le_add le_rfl ?_))
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)) (Nat.cast_nonneg _)
    simpa using ht.trans (le_mul_of_one_le_left' hK : B ≤ K*B)
  | succ k hk ih =>
    have hl := mul_pos (Int.natCast_pos.mpr hk) hm
    let g (i : ℤ) := γ + m*ν + i*(w:ℝ)
    have ht := join_sum_le (U := fun i => stripPeak hl ν (g i) w p q ξ δ)
      (F := stripPeak (add_pos hm hl) ν γ w p q ξ δ)
      m (measurable_stripPeak ..) (measurable_stripPeak ..)
      (fun _ => measurable_stripPeak ..) (hb γ) (fun i => ih (g i)) hs
      (stripPeak_recursion hm hl ν γ hw p q hξ hδ)
    rw [pow_succ']
    simpa only [Nat.cast_succ, add_mul, one_mul, add_comm m] using ht

theorem strip_first_mean (hm : 0 < m) (hw : 0 < w) (hδ : 0 ≤ δ) {R : ℝ} (hν : |ν| ≤ R)
    (hb : ∀ γ, (∫⁻ ω, cutPeak m ν γ w w p q ξ (2*δ) ω ∂iid μ) ≤
      ENNReal.ofReal restBound * 12) (γ : ℝ) :
    (∫⁻ ω, stripPeak hm ν γ w p q ξ (2*δ) ω ∂iid μ) ≤
      ENNReal.ofReal (Real.exp (2*δ*R)*(restBound*12)) := by
  refine (lintegral_mono (stripPeak_base hm ν γ hw p q ξ hδ)).trans ?_
  rw [lintegral_const_mul _ (measurable_cutPeak ..),
    ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_mul restBound_pos.le]
  have h12 : ENNReal.ofReal (12:ℝ) = 12 := by norm_num
  rw [h12]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left hν (by positivity)))) (hb γ)

theorem endpoint_exp_le (hm : 0 < m) (hw : 0 < w) (hξ : 0 ≤ ξ) (hδ : 0 ≤ δ)
    {K B C : ℝ} (hK : 1 ≤ K) (hC : K*B ≤ C) (hC' : 1 ≤ C)
    (hs : (∑' i : ℤ, ENNReal.ofReal (Real.exp (δ*(2-|(i:ℝ)|)))) ≤ ENNReal.ofReal K)
    (hb : ∀ γ, (∫⁻ ω, stripPeak hm (outerSlope μ p hm) γ w p q ξ (2*δ) ω ∂iid μ)
        ≤ ENNReal.ofReal B)
    (k : ℕ) (hk : 0 < k) (j : ℕ) :
    (∫⁻ ω, ENNReal.ofReal (Real.exp (ξ * endpointValue ω p q
       (mul_pos (Int.natCast_pos.mpr hk) hm) (Int.natCast_nonneg j)
       + δ * |(j:ℝ) - k*(firstMin μ p hm : ℝ)| / w)) ∂iid μ) ≤ ENNReal.ofReal (C^k) := by
  have h₁ : 1 ≤ ENNReal.ofReal K := by simpa using ENNReal.ofReal_le_ofReal hK
  have ht := strip_induction hm hw hξ hδ h₁ hs hb k hk 0
  refine le_trans (lintegral_mono ?_) (ht.trans ?_)
  · intro ω
    have hkm := mul_pos (Int.natCast_pos.mpr hk) hm
    have ha := le_stripPeak hkm (outerSlope μ p hm) p q ξ δ ω (w := w) (γ := 0)
      (by simp : |((0:ℤ) : ℝ) - 0| ≤ w) (Int.natCast_nonneg j)
    have hmul : (((k:ℤ)*m : ℤ) : ℝ) * outerSlope μ p hm = k * (firstMin μ p hm : ℝ) := by
      rw [outerSlope, Int.cast_mul, Int.cast_natCast, mul_assoc,
        mul_div_cancel₀ _ (Int.cast_pos.mpr hm).ne']
    simpa only [hmul, Int.cast_natCast, sub_zero] using ha
  · rw [← ENNReal.ofReal_mul (zero_le_one.trans hK), ENNReal.ofReal_pow
      (zero_le_one.trans hC')]
    exact pow_le_pow_left' (ENNReal.ofReal_le_ofReal hC) k

end LPP.Tube
