module

public import LPP.LowerTail.MassScaleScalar
public import LPP.LowerTail.AntiConcentration
public import LPP.LowerTail.MassWindow

/-!
# The scale product in Proposition 3.3, pp. 38–41

Apply the marked-site estimate to a window carrying at least half
of the joint score and terminal law.
-/

@[expose] public section
noncomputable section
open MeasureTheory

namespace LPP.LowerTail

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

/-- The third bound of (3.7), uniform in the label and the height. -/
theorem freeAbsMean_sq_mul_width_lower (hμ : ConditionB μ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (p : ℝ), (∫ t, t ∂μ) < p → ∀ {m : ℤ} (hm : 0 < m),
      c * m ≤ freeAbsMean μ p hm ^ 2 * width μ p hm := by
  obtain ⟨c₀, c, h₀, hc, hw⟩ := window_bound hμ
  obtain ⟨K, hK, hmass⟩ := exists_massWindow hμ
  have hδ := weightSpread_pos hμ
  refine ⟨min (c * weightSpread μ ^ 2 / 3) (c₀ ^ 2 / (1024 * K)), by positivity, ?_⟩
  intro p hp m hm
  obtain ⟨E, hcard, hprob⟩ := hmass p hp hm
  have hw' : 1 ≤ (width μ p hm : ℝ) := by
    have hpos : 1 ≤ width μ p hm := widthAt_pos hμ hp (hm := hm) le_rfl
    exact_mod_cast hpos
  have hd := freeAbsMean_pos hμ hp hm
  have hbound := hw p hp hm E (a := -4 * freeAbsMean μ p hm)
    (b := 4 * freeAbsMean μ p hm) (by linarith only [hd])
  exact massScale_scalar h₀ hK hδ (Int.cast_pos.mpr hm)
    (free_estimates hμ hp hm).2.1 hw' (Nat.cast_nonneg E.card) hcard hprob hbound

end LPP.LowerTail

