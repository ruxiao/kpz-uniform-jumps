module

public import LPP.Tube.CutPeak
public import LPP.Tube.Deviation
import Mathlib.Tactic.Ring

/-!
# From the moment of the maximum to (3.17), p. 47

A normalized score with a transverse penalty has exponential parameter θ.
Its separate parameters for the score and the displacement are θ/A and θc.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace LPP.Tube

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {m : ℤ} {ν γ D C₀ W : ℝ} {w : ℕ}
  {p q B A θ c M z : ℝ}

/-- Each visited vertex of every allowed piece supplies a term of the supremum. -/
theorem exp_le_cutPeak (ω : Site → ℝ) (p q A θ c : ℝ) (w : ℕ)
    {b : Piece} (hx : 0 ≤ b.start.2) (hy : b.finish.2 < 2*m)
    (hs : |position ν b.start - γ| ≤ W) {v : Site} (hv : b.path.Visits v) :
    ENNReal.ofReal (Real.exp (θ * (b.score ω p q / A + c * |position ν v - γ| / w))) ≤
      cutPeak m ν γ W w p q (θ/A) (θ*c) ω := by
  rw [show θ * (b.score ω p q / A + c * |position ν v - γ| / w) =
      θ/A * b.score ω p q + θ*c * |position ν v - γ| / w by ring]
  refine le_iSup_of_le (⟨b, hx, hy, hs⟩ : initialPieces m ν γ W) ?_
  exact le_iSup_of_le (⟨v, hv⟩ : {v // b.path.Visits v}) le_rfl

/-- A deviation witness implies that the exponential supremum is large. -/
theorem deviation_le_cutPeak (hθ : 0 < θ) {ω : Site → ℝ}
    (h : ω ∈ deviation m ν γ w p q A c z) :
    ENNReal.ofReal (Real.exp (θ*z)) ≤ cutPeak m ν γ w w p q (θ/A) (θ*c) ω := by
  obtain ⟨b, hx, hy, hs, v, hv, hgt⟩ := h
  exact (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left hgt.le hθ.le))).trans
    (exp_le_cutPeak ω p q A θ c w hx hy hs hv)

/-- Markov's inequality written for an exponential upper bound. -/
theorem exp_event_le {E : Set (Site → ℝ)} (hE : MeasurableSet E)
    {F : (Site → ℝ) → ℝ≥0∞} (hM : 0 ≤ M)
    (hm : (∫⁻ ω, F ω ∂iid μ) ≤ ENNReal.ofReal M)
    (ht : ∀ ω ∈ E, ENNReal.ofReal (Real.exp z) ≤ F ω) :
    (iid μ).real E ≤ M * Real.exp (-z) := by
  have hi : (∫⁻ ω, E.indicator (fun _ => ENNReal.ofReal (Real.exp z)) ω ∂iid μ) ≤
      ENNReal.ofReal M := by
    refine le_trans (lintegral_mono ?_) hm
    intro ω
    by_cases hω : ω ∈ E
    · rw [indicator_of_mem hω]
      exact ht ω hω
    rw [indicator_of_notMem hω]
    exact zero_le
  rw [lintegral_indicator_const hE, ← ofReal_measureReal (measure_ne_top _ _),
    ← ENNReal.ofReal_mul (Real.exp_pos z).le, ENNReal.ofReal_le_ofReal_iff hM] at hi
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_comm]
  exact hi

/-- Equation (3.17) in the direction ν from the fixed crossing and remainder
bounds. The constant twelve includes the sum over both signs at each exit. -/
theorem deviation_tail (hν : 0 ≤ ν) (hC : 2 * (1+ν) ≤ C₀ * w)
    (hC₀ : 1 ≤ C₀) (hD : C₀ < D) (hB : |p-q| ≤ B) (hw : 0 < w)
    (hA : 0 < A) (hθ : 0 < θ) (hc : 0 < c) (hcθ : c ≤ θ)
    (hcD : θ*c*D ≤ 1/4) (hM : 0 ≤ M)
    (hcross : ∀ γ σ : ℝ, |σ| = 1 →
      (pieceFactors (crossings m ν γ D w C₀ σ) p q (θ/A) B (div_pos hθ hA).le).mean μ ≤ 1/4)
    (hrem : ∀ γ : ℝ, (pieceFactors (pieces (tube m ν γ D w)) p q (θ/A) 0
      (div_pos hθ hA).le).optional.mean μ ≤ ENNReal.ofReal M) :
    ∀ γ z : ℝ, 0 ≤ z → (iid μ).real (deviation m ν γ w p q A c z) ≤
      (12 * M) * Real.exp (-c * z) := by
  intro γ z hz
  have hW : (w : ℝ) ≤ C₀ * w := le_mul_of_one_le_left (Nat.cast_nonneg _) hC₀
  have hm := cutPeak_mean_le hν hC hD hw hW hB (div_pos hθ hA).le (mul_pos hθ hc).le
    hcD hcross hrem γ
  have he : ENNReal.ofReal M * 12 = ENNReal.ofReal (12 * M) := by
    rw [mul_comm (12 : ℝ), ENNReal.ofReal_mul hM]
    norm_num
  rw [he] at hm
  refine (exp_event_le (measurableSet_deviation ..) (by positivity : 0 ≤ 12 * M)
    hm (fun _ h => deviation_le_cutPeak hθ h)).trans ?_
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  rw [neg_mul]
  exact neg_le_neg (mul_le_mul_of_nonneg_right hcθ hz)

end LPP.Tube
