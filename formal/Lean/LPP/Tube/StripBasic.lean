module

public import LPP.Tube.CutPeak
public import LPP.LowerTail.Short
import LPP.LowerTail.FreeUnique
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Entrance into the next horizontal strip, p. 47

The two heights can be different. The first entrance fixes the same
intermediate column for the optimum in each of the two environments.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace LPP.Tube

open LowerTail

variable {m l x y : ℤ} {ν γ p q ξ δ : ℝ} {w : ℕ}

/-- The exponential maximum between a short interval on the bottom row
and first entrance into the top row, penalized by the terminal deviation. -/
def stripPeak (hm : 0 < m) (ν γ : ℝ) (w : ℕ) (p q ξ δ : ℝ) (ω : Site → ℝ) : ℝ≥0∞ :=
  ⨆ x : ℤ, ⨆ _ : |(x : ℝ) - γ| ≤ w, ⨆ y : ℤ, ⨆ hy : x ≤ y,
    ENNReal.ofReal (Real.exp (ξ * endpointValue ω p q hm hy +
      δ * |(y : ℝ) - γ - m*ν| / w))

theorem measurable_stripPeak (hm : 0 < m) (ν γ : ℝ) (w : ℕ) (p q ξ δ : ℝ) :
    Measurable (stripPeak hm ν γ w p q ξ δ) := by
  refine Measurable.iSup fun x => Measurable.iSup fun _ =>
    Measurable.iSup fun y => Measurable.iSup fun hy => ?_
  have h : Measurable fun ω => endpointValue ω p q hm hy :=
    measurable_rowValue_of_rows (W := id) p q _ (fun v _ _ => measurable_pi_apply v)
  exact ((measurable_const.mul h).add measurable_const).exp.ennreal_ofReal

theorem le_stripPeak (hm : 0 < m) (ν : ℝ) (p q ξ δ : ℝ) (ω : Site → ℝ)
    (hx : |(x : ℝ) - γ| ≤ w) (hy : x ≤ y) :
    ENNReal.ofReal (Real.exp (ξ * endpointValue ω p q hm hy +
      δ * |(y : ℝ) - γ - m*ν| / w)) ≤ stripPeak hm ν γ w p q ξ δ ω := by
  refine le_iSup_of_le x (le_iSup_of_le hx (le_iSup_of_le y (le_iSup_of_le hy ?_)))
  exact le_rfl

private theorem upper_rowValue (ω η : Site → ℝ) (p q : ℝ) (hl : 0 < l)
    (h : north (x,m-1) ≤ (y,m+l-1)) :
    rowValue (joinRows m (ω,η)) p q h = endpointValue (translate (0,m) η) p q hl h.1 := by
  have k : ((x,0) : Site) ≤ (y,l-1) := ⟨h.1, by dsimp; omega⟩
  change _ = rowValue _ _ _ k
  rw [rowValue_translate _ _ _ hl h (by simp [north]),
    rowValue_translate _ _ _ hl k (by simp)]
  apply endpointValue_congr_rows
  intro v hv _
  simp [translate, north, joinRows, add_assoc, Prod.mk_add_mk, show ¬ v.2 + m < m by omega]

/-- Splitting a point-to-point score at the first entrance into the next
slab, retaining the actual column of the entrance. -/
theorem strip_endpoint_split (ω η : Site → ℝ) (p q : ℝ) (hm : 0 < m) (hl : 0 < l)
    (hy : x ≤ y) :
    ∃ (b : ℤ) (hb : x ≤ b) (hby : b ≤ y),
      endpointValue (joinRows m (ω,η)) p q (add_pos hm hl) hy ≤
        endpointValue ω p q hm hb + endpointValue (translate (0,m) η) p q hl hby := by
  have h : ((x,0) : Site) ≤ (y,m+l-1) := ⟨hy, by dsimp; omega⟩
  obtain ⟨a, ha⟩ := exists_optimal_piece (joinRows m (ω,η)) p q h
  obtain ⟨⟨b,t⟩, ht, u, v, rfl⟩ := split_first_entrance a hm (by change m ≤ m+l-1; omega)
  change t = m-1 at ht
  subst t
  refine ⟨b, u.le.1, v.le.1, ?_⟩
  change rowValue _ _ _ h ≤ _
  rw [← ha, Path.rowScore_append]
  refine add_le_add ((u.rowScore_le _ _ _).trans_eq ?_) ((v.rowScore_le _ _ _).trans_eq ?_)
  · exact endpointValue_congr_rows p q hm _ fun _ _ hv => ite_eq_left hv
  exact upper_rowValue ω η p q hl v.le

end LPP.Tube
