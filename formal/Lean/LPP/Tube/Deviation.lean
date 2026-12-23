module

public import LPP.Tube.Outside

/-! # The passage and transverse deviation event of (3.17), pp. 44–48 -/

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace LPP.Tube

/-- A piece in the original rows starts near the reference line, and at
some visited vertex its normalized score plus transverse cost exceeds `z`. -/
def deviation (m : ℤ) (ν γ : ℝ) (w : ℕ) (p q A c z : ℝ) : Set (Site → ℝ) :=
  {ω | ∃ b : Piece, 0 ≤ b.start.2 ∧ b.finish.2 < 2*m ∧ |position ν b.start - γ| ≤ (w:ℝ) ∧
    ∃ v : Site, b.path.Visits v ∧ z < b.score ω p q / A + c * |position ν v - γ| / w}

theorem deviation_antitone (m : ℤ) (ν γ : ℝ) (w : ℕ) (p q A c : ℝ) :
    Antitone (deviation m ν γ w p q A c) := by
  rintro z z' hz ω ⟨b,h₁,h₂,h₃,v,hv,hs⟩
  exact ⟨b,h₁,h₂,h₃,v,hv,hz.trans_lt hs⟩

theorem measurableSet_deviation (m : ℤ) (ν γ : ℝ) (w : ℕ) (p q A c z : ℝ) :
    MeasurableSet (deviation m ν γ w p q A c z) := by
  have hc (P : Prop) : MeasurableSet {_ω : Site → ℝ | P} := by
    by_cases h : P <;> simp [h]
  simp only [deviation, ofPred_exists, ofPred_and]
  refine MeasurableSet.iUnion fun b => (hc _).inter ((hc _).inter ((hc _).inter
    (MeasurableSet.iUnion fun v => (hc _).inter ?_)))
  have hm : Measurable fun ω => b.score ω p q :=
    ((b.path.measurable_departure.add (measurable_pi_apply _)).sub measurable_const).sub
      measurable_const
  exact measurableSet_lt measurable_const ((hm.div_const _).add measurable_const)

end LPP.Tube
