module

public import LPP.LowerTail.Scales
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Numerical step of the lower bound in (3.7), p. 41

For c m ≥ 3 the loss exp(−c m) is at most a quarter, so at least a quarter
of the probability mass survives. For c m ≤ 3 a uniform positive lower
bound on the first absolute moment suffices.
-/

@[expose] public section
noncomputable section

namespace LPP.LowerTail

variable {c₀ c K δ m d w N P : ℝ}

private theorem massScale_large (h₀ : 0 < c₀) (hK : 0 < K) (hm : 0 < m)
    (hd : 0 < d) (hN : 0 ≤ N) (hcard : N ≤ K * w)
    (hprob : 1 / 2 ≤ P) (hlarge : 3 ≤ c * m)
    (hwindow : c₀ * m * (P - Real.exp (-c * m)) ≤ (4 * d - -4 * d) * Real.sqrt (m * N)) :
    c₀ ^ 2 / (1024 * K) * m ≤ d ^ 2 * w := by
  have hexp : Real.exp (-c * m) ≤ 1 / 4 := by
    rw [neg_mul, Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num)
      ((show (4 : ℝ) ≤ c * m + 1 by linarith only [hlarge]).trans (Real.add_one_le_exp _))
  have ha : c₀ * m * (1 / 4) ≤ 8 * d * Real.sqrt (m * N) := by
    rw [show (8 : ℝ) * d = 4 * d - -4 * d by ring]
    exact (mul_le_mul_of_nonneg_left (by linarith only [hprob, hexp])
      (mul_pos h₀ hm).le).trans hwindow
  have hb := pow_le_pow_left₀ (by positivity) ha 2
  rw [mul_pow (8 * d), Real.sq_sqrt (mul_nonneg hm.le hN)] at hb
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ hm
  have hc := mul_le_mul_of_nonneg_left hcard (show 0 ≤ d ^ 2 * m by positivity)
  linarith only [hb, hc]

/-- The constants are independent of the height, actual window,
and label. Here d is the first absolute moment, w the width, N the
cardinality of the chosen window, and P its joint probability. -/
theorem massScale_scalar (h₀ : 0 < c₀) (hK : 0 < K) (hδ : 0 < δ)
    (hm : 0 < m) (hd : δ ≤ d) (hw : 1 ≤ w) (hN : 0 ≤ N) (hcard : N ≤ K * w)
    (hprob : 1 / 2 ≤ P)
    (hwindow : c₀ * m * (P - Real.exp (-c * m)) ≤ (4 * d - -4 * d) * Real.sqrt (m * N)) :
    min (c * δ ^ 2 / 3) (c₀ ^ 2 / (1024 * K)) * m ≤ d ^ 2 * w := by
  rcases le_total (c * m) 3 with hsmall | hlarge
  · refine (mul_le_mul_of_nonneg_right (min_le_left _ _) hm.le).trans ?_
    have h₁ := mul_le_mul_of_nonneg_right hsmall (sq_nonneg δ)
    have h₂ := pow_le_pow_left₀ hδ.le hd 2
    have h₃ := mul_le_mul_of_nonneg_left hw (sq_nonneg d)
    linarith only [h₁, h₂, h₃]
  · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hm.le).trans
      (massScale_large h₀ hK hm (hδ.trans_le hd) hN hcard hprob hlarge hwindow)

end LPP.LowerTail


