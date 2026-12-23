import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

noncomputable section
open MeasureTheory Set
namespace KpzJumpAudit

/-- A base event of probability at least 1/2 survives two bad events
of probability at most 1/8 each. -/
theorem good_event_prob {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (E B C : Set Ω)
    (hE : MeasurableSet E) (hB : MeasurableSet B) (hC : MeasurableSet C)
    (he : (1/2:ℝ)≤P.real E) (hb : P.real B≤1/8) (hc : P.real C≤1/8) :
    (1/4:ℝ)≤P.real (E\(B∪C)) := by
  have hsub : E⊆(E\(B∪C))∪(B∪C) := by
    intro x hx
    by_cases h : x∈B∪C
    · exact Or.inr h
    · exact Or.inl ⟨hx,h⟩
  have h := (measureReal_mono (μ := P) hsub).trans (measureReal_union_le _ _)
  have h' := measureReal_union_le (μ := P) B C
  linarith only [h,h',he,hb,hc]

theorem integral_linear_on_good {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (E : Set Ω) (he : MeasurableSet E)
    (F : Ω → ℝ) (hF : Integrable F P) (hn : ∀ᵐ ω ∂P,0≤F ω)
    (L : ℝ) (hL : 0≤L) (hE : ∀ᵐ ω ∂P,ω∈E→L≤F ω)
    (hp : (1/4:ℝ)≤P.real E) :
    L/4≤∫ ω,F ω ∂P := by
  have hi : Integrable (E.indicator fun _ => L) P := (integrable_const L).indicator he
  have H : ∀ᵐ ω ∂P,E.indicator (fun _ => L) ω ≤ F ω := by
    filter_upwards [hn,hE] with ω hω hw
    by_cases h : ω∈E
    · rw [indicator_of_mem h]
      exact hw h
    · rw [indicator_of_notMem h]
      exact hω
  have h := integral_mono_ae hi hF H
  rw [integral_indicator he,setIntegral_const,smul_eq_mul] at h
  exact (by nlinarith only [mul_le_mul_of_nonneg_right hp hL,h] :
    L/4≤∫ ω,F ω ∂P)

#print axioms good_event_prob
#print axioms integral_linear_on_good
end KpzJumpAudit
