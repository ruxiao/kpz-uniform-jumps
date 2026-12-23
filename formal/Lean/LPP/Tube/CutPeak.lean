module

public import LPP.Tube.CutProduct
public import LPP.Tube.CutSum
import Mathlib.Tactic.Linarith

/-!
# Exponential bound over all initial pieces, p. 47

The inner supremum ranges over the actual visited vertices and hence
incorporates the largest transverse deviation. The initial tolerance W
can be any real number up to C₀ times the width.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace LPP.Tube

/-- Pieces in the original rows that begin near the chosen center. -/
def initialPieces (m : ℤ) (ν γ W : ℝ) : Set Piece :=
  {a | 0 ≤ a.start.2 ∧ a.finish.2 < 2*m ∧ |offset ν γ a.start| ≤ W}

/-- The exponential supremum on p. 47. -/
def cutPeak (m : ℤ) (ν γ W : ℝ) (w : ℕ) (p q ξ c : ℝ) (ω : Site → ℝ) : ℝ≥0∞ :=
  ⨆ a : initialPieces m ν γ W, ⨆ t : {t // a.val.path.Visits t},
    ENNReal.ofReal (Real.exp (ξ * a.val.score ω p q + c * |offset ν γ t.val| / w))

theorem measurable_cutPeak (m : ℤ) (ν γ W : ℝ) (w : ℕ) (p q ξ c : ℝ) :
    Measurable (cutPeak m ν γ W w p q ξ c) := by
  refine Measurable.iSup fun a => Measurable.iSup fun t => ?_
  have hm : Measurable fun ω => a.val.score ω p q :=
    ((a.val.path.measurable_departure.add (measurable_pi_apply _)).sub measurable_const).sub
      measurable_const
  exact ((measurable_const.mul hm).add measurable_const).exp.ennreal_ofReal

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {m : ℤ} {ν γ D C₀ c W : ℝ} {w : ℕ}
  {x y : Site} {a : Path x y} {ss : List Bool} {l : List Piece} {r : Option Piece}
  {p q B ξ : ℝ} {M : ℝ≥0∞}

/-- Individual contribution, including the displacement penalty. -/
theorem Cuts.weighted_le (h : Cuts m ν D w C₀ γ a ss l r) (ω : Site → ℝ)
    (hB : |p - q| ≤ B) (hξ : 0 ≤ ξ) (hc : 0 ≤ c) (hw : 0 < w) (hR : 0 ≤ D*w)
    (t : Site) (ht : a.Visits t) :
    ENNReal.ofReal (Real.exp (ξ * a.rowScore ω p q + c * |offset ν γ t| / w)) ≤
      cutProduct m ν D w C₀ γ p q ξ B hξ ss ω *
        ENNReal.ofReal (Real.exp (c * ((ss.length : ℝ) + 3) * D)) := by
  rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine mul_le_mul' (h.le_cutProduct ω hB hξ)
    (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
  rw [div_le_iff₀ (Nat.cast_pos.mpr hw)]
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (h.displacement hR t ht) hc

theorem cutPeak_le_tsum (hν : 0 ≤ ν) (hC : 2 * (1 + ν) ≤ C₀ * w) (hD : C₀ < D)
    (hw : 0 < w) (hW : W ≤ C₀*w) (hB : |p-q| ≤ B) (hξ : 0 ≤ ξ) (hc : 0 ≤ c)
    (m : ℤ) (γ : ℝ) (ω : Site → ℝ) :
    cutPeak m ν γ W w p q ξ c ω ≤
      ∑' ss : List Bool, cutProduct m ν D w C₀ γ p q ξ B hξ ss ω *
        ENNReal.ofReal (Real.exp (c * ((ss.length : ℝ) + 3) * D)) := by
  have hR : 0 ≤ D * w := (by positivity : (0 : ℝ) ≤ 2 * (1 + ν)).trans (crossing_radius hC hD)
  refine iSup_le fun a => ?_
  obtain ⟨hx, hy, hs⟩ := a.property
  obtain ⟨ss, l, r, ht⟩ := exists_cuts hν hC hD a.val.path hx hy (hs.trans hW)
  refine iSup_le fun t => ?_
  exact (ht.weighted_le ω hB hξ hc hw hR t.val t.property).trans (le_tsum
    (fun us : List Bool => cutProduct m ν D w C₀ γ p q ξ B hξ us ω *
      ENNReal.ofReal (Real.exp (c * ((us.length : ℝ) + 3) * D))) ss)

/-- The exponential estimate before the last use of Markov's inequality on
p. 47, from a quarter per completed crossing and M for an optional remainder. -/
theorem cutPeak_mean_le (hν : 0 ≤ ν) (hC : 2 * (1 + ν) ≤ C₀ * w) (hD : C₀ < D)
    (hw : 0 < w) (hW : W ≤ C₀*w) (hB : |p-q| ≤ B) (hξ : 0 ≤ ξ) (hc : 0 ≤ c)
    (hcD : c * D ≤ 1/4)
    (hcross : ∀ γ σ : ℝ, |σ| = 1 →
      (pieceFactors (crossings m ν γ D w C₀ σ) p q ξ B hξ).mean μ ≤ 1/4)
    (hrem : ∀ γ : ℝ, (pieceFactors (pieces (tube m ν γ D w)) p q ξ 0 hξ).optional.mean μ ≤ M)
    (γ : ℝ) :
    (∫⁻ ω, cutPeak m ν γ W w p q ξ c ω ∂iid μ) ≤ M * 12 := by
  refine (lintegral_mono (cutPeak_le_tsum hν hC hD hw hW hB hξ hc m γ)).trans ?_
  have hme (ss : List Bool) : Measurable (fun ω =>
      cutProduct m ν D w C₀ γ p q ξ B hξ ss ω *
        ENNReal.ofReal (Real.exp (c * ((ss.length : ℝ) + 3) * D))) :=
    (measurable_cutProduct ..).mul measurable_const
  rw [lintegral_tsum (fun ss => (hme ss).aemeasurable)]
  refine le_trans ?_ (tsum_crossing_weights_le hcD M)
  refine tsum_le_tsum fun ss => ?_
  rw [lintegral_mul_const _ (measurable_cutProduct ..)]
  exact mul_le_mul' (cutProduct_mean_le hξ hcross hrem γ ss) le_rfl

end LPP.Tube
