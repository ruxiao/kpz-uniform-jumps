module

public import LPP.Tube.StripBase
public import LPP.Tube.StripGeometry
import Mathlib.Tactic.Linarith

/-!
# First-entrance recursion for the exponential strip maximum, p. 47

Each intermediate column chooses a deterministic interval. The contribution
of the optimal path is bounded by that single term of the sum, which uses
independent fields on the two sides of the cut.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace LPP.Tube

open LowerTail

variable {m l x y : ℤ} {ν γ p q ξ δ : ℝ} {w : ℕ}

/-- Each fixed pair of endpoints can be bounded using one interval index. -/
theorem strip_endpoint_le (hm : 0 < m) (hl : 0 < l)
    (ν : ℝ) (hw : 0 < w) (p q : ℝ) (hξ : 0 ≤ ξ) (hδ : 0 ≤ δ) (ω η : Site → ℝ)
    (hx : |(x : ℝ) - γ| ≤ w) (hy : x ≤ y) :
    ∃ i : ℤ, ENNReal.ofReal (Real.exp
        (ξ * endpointValue (joinRows m (ω,η)) p q (add_pos hm hl) hy +
          δ * |(y : ℝ) - γ - ((m+l : ℤ) : ℝ)*ν| / w)) ≤
      ENNReal.ofReal (Real.exp (δ * (2 - |(i : ℝ)|))) *
        stripPeak hm ν γ w p q ξ (2*δ) ω *
        stripPeak hl ν (γ + m*ν + i*(w : ℝ)) w p q ξ δ (translate (0,m) η) := by
  obtain ⟨b, hb, hby, he⟩ := strip_endpoint_split ω η p q hm hl hy
  have hi := stripIndex_mem m ν γ hw b
  have hd := strip_penalty l y hw hδ hi
  refine ⟨stripIndex m ν γ w b, le_trans ?_
    (mul_le_mul' (mul_le_mul' le_rfl (le_stripPeak hm ν p q ξ (2*δ) ω hx hb))
      (le_stripPeak hl ν p q ξ δ (translate (0,m) η) hi hby))⟩
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  linarith only [mul_le_mul_of_nonneg_left he hξ, hd]

/-- The summable weight on i absorbs the possible displacement of the new
initial interval. The upper slab sees only the translated second field. -/
theorem stripPeak_recursion (hm : 0 < m) (hl : 0 < l) (ν γ : ℝ) (hw : 0 < w)
    (p q : ℝ) (hξ : 0 ≤ ξ) (hδ : 0 ≤ δ) (ω η : Site → ℝ) :
    stripPeak (add_pos hm hl) ν γ w p q ξ δ (joinRows m (ω,η)) ≤
      ∑' i : ℤ, ENNReal.ofReal (Real.exp (δ * (2 - |(i : ℝ)|))) *
        stripPeak hm ν γ w p q ξ (2*δ) ω *
        stripPeak hl ν (γ + m*ν + i*(w : ℝ)) w p q ξ δ (translate (0,m) η) := by
  refine iSup_le fun x => iSup_le fun hx => iSup_le fun y => iSup_le fun hy => ?_
  obtain ⟨i, hi⟩ := strip_endpoint_le hm hl ν hw p q hξ hδ ω η hx hy
  refine le_trans hi ?_
  exact le_tsum (fun i : ℤ => ENNReal.ofReal (Real.exp (δ * (2 - |(i : ℝ)|))) *
    stripPeak hm ν γ w p q ξ (2*δ) ω *
    stripPeak hl ν (γ + m*ν + i*(w : ℝ)) w p q ξ δ (translate (0,m) η)) i

end LPP.Tube
