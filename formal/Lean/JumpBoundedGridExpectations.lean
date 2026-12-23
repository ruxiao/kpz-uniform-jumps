import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Tactic

noncomputable section
open Classical MeasureTheory Set Filter
open scoped ENNReal
namespace KpzJumpAudit

/-- A uniform expectation bound on all nested grid change counts
implies an almost sure common finite bound; this is not an assumption
on the continuum process or its jump set. -/
theorem bounded_grid_expectations {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ→Ω→ℕ) (hm : ∀ n,Measurable (X n))
    (hmono : ∀ n m,n≤ m→∀ ω,X n ω≤ X m ω)
    (C : ℝ≥0∞) (hC : C≠∞)
    (hE : ∀ n,∫⁻ ω,(X n ω:ℝ≥0∞) ∂μ≤ C) :
    ∀ᵐ ω ∂μ,∃ K : ℕ,∀ n,X n ω≤ K := by
  let Y (n : ℕ) (ω : Ω) : ℝ≥0∞ := X n ω
  have hYm : ∀ n,Measurable (Y n) := fun n=>(measurable_of_countable (fun k : ℕ=>(k:ℝ≥0∞))).comp (hm n)
  have hYo : Monotone Y := fun n m h ω=>by dsimp [Y]; exact_mod_cast hmono n m h ω
  have hS : (∫⁻ ω,⨆ n,Y n ω ∂μ)≤ C := by
    rw [lintegral_iSup hYm hYo]
    exact iSup_le hE
  have hSm : Measurable (fun ω=>⨆ n,Y n ω) := Measurable.iSup hYm
  filter_upwards [ae_lt_top hSm (ne_top_of_le_ne_top hC hS)] with ω hω
  obtain ⟨K,hK⟩ := exists_nat_gt (⨆ n,Y n ω).toReal
  refine ⟨K,fun n=>?_⟩
  have hh := ENNReal.toReal_mono hω.ne (le_iSup (fun n=>Y n ω) n)
  change (↑(X n ω):ℝ≥0∞).toReal≤_ at hh
  rw [ENNReal.toReal_natCast] at hh
  exact_mod_cast hh.trans hK.le

#print axioms bounded_grid_expectations
end KpzJumpAudit
