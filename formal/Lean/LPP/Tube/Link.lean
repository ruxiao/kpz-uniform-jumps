module

public import LPP.Tube.Exchange
public import LPP.Tube.SelectionRows
public import LPP.LowerTail.OuterLoss
import Mathlib.Tactic.Linarith

/-! # Failure of a given exterior connection, p. 45 -/

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace LPP.Tube
open LowerTail

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {x y : Site} {p q C H A : ℝ}

def badLink (p q : ℝ) (h : x ≤ y) (R : ℝ) : Set (Site → ℝ) :=
  {ω | rowValue ω p q h < -R}

theorem measurableSet_badLink (p q : ℝ) (h : x ≤ y) (R : ℝ) :
    MeasurableSet (badLink p q h R) :=
  measurableSet_lt (measurable_rowValue_of_rows (W := id) p q h
    (fun v _ _ => measurable_pi_apply v)) measurable_const

theorem onRows_badLink (p q : ℝ) (h : x ≤ y) (R : ℝ) :
    OnRows (fun z => x.2 ≤ z ∧ z ≤ y.2) (badLink p q h R) := by
  intro ω η he
  have hv (v : Site) (hl : x ≤ v) (hu : v < y) := he v ⟨hl.2,hu.le.2⟩
  have hh : passage ω h = passage η h :=
    le_antisymm (passage_mono_on h (fun v hl hu => (hv v hl hu).le))
      (passage_mono_on h (fun v hl hu => (hv v hl hu).ge))
  simp only [badLink, mem_ofPred_eq, rowValue, hh, he y ⟨h.2,le_rfl⟩]

theorem badLink_le (hμ : ConditionB μ) (h : x ≤ y) (ha : 0 < A) (hh : 0 < H)
    (hc : (∫ ω, (rowValue ω p q h)⁻ ∂iid μ) ≤ C*A) :
    (iid μ).real (badLink p q h (H*A)) ≤ C/H := by
  have hm := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => negPart_nonneg _)
    (integrable_rowValue_loss hμ p q h) (H*A)
  refine (measureReal_mono (s₂ := {ω | H*A ≤ (rowValue ω p q h)⁻}) ?_).trans ?_
  · intro ω hω
    change rowValue ω p q h < -(H*A) at hω
    exact (show H*A ≤ -rowValue ω p q h by linarith).trans le_sup_left
  · apply le_of_mul_le_mul_left _ (mul_pos hh ha)
    exact hm.trans (hc.trans_eq (by field_simp))

end LPP.Tube
