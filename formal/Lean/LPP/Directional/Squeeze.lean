module

public import LPP.Directional.Fiber
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Shrinking random intervals, p. 51

Only the conditional laws at two neighboring labels are needed at any one
time. There is no assumption of a jointly measurable, label-indexed choice
of stationary fields.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter

namespace LPP.Directional

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
  [StandardBorelSpace Ω] [Nonempty Ω] [MeasurableEq E]
  {ν : Measure Ω} [IsProbabilityMeasure ν] {π : Measure E} [IsProbabilityMeasure π]
  {w : Ω → E} {P : Ω → Prop}

/-- If a full measure predicate is bracketed using any two states of the
neighboring laws over the same observation, the expected length is a
sufficient bound on the error. -/
theorem fiber_squeeze (hw : MeasurePreserving w ν π) (hP : ∀ᵐ s ∂ν, P s)
    (f : Ω → ℝ) (R : Ω → ℝ → ℝ → Prop)
    (h : ∀ δ : ℝ, 0 < δ → ∃ (α β : ProbabilityMeasure Ω) (A B : Ω → Prop),
      MeasurePreserving w (α : Measure Ω) π ∧ MeasurePreserving w (β : Measure Ω) π ∧
      (∀ᵐ a ∂(α : Measure Ω), A a) ∧ (∀ᵐ b ∂(β : Measure Ω), B b) ∧
      Integrable f (α : Measure Ω) ∧ Integrable f (β : Measure Ω) ∧
      (∫ b, f b ∂(β : Measure Ω)) - (∫ a, f a ∂(α : Measure Ω)) < δ ∧
      ∀ s a b, P s → A a → B b → w a = w s → w b = w s →
        f a ≤ f b ∧ R s (f a) (f b)) :
    ∀ᵐ s ∂ν, ∀ ε : ℝ, 0 < ε → ∃ x y, y - x < ε ∧ R s x y := by
  have hh (δ : ℝ) (hδ : 0 < δ) :
      ∃ g : Ω → ℝ, Integrable g ν ∧ (∫ s, g s ∂ν) < δ ∧
        ∀ᵐ s ∂ν, 0 ≤ g s ∧ ∃ x y, y - x ≤ g s ∧ R s x y := by
    obtain ⟨α,β,A,B,hα,hβ,ha,hb,hfa,hfb,hm,hR⟩ := h δ hδ
    obtain ⟨u,hu,heu,hau⟩ := fiber_mean hα ha hfa
    obtain ⟨v,hv,hev,hbv⟩ := fiber_mean hβ hb hfb
    have hi := hv.sub hu
    refine ⟨(v - u) ∘ w, hw.integrable_comp_of_integrable hi, ?_, ?_⟩
    · have he := integral_map hw.measurable.aemeasurable
        (show AEStronglyMeasurable (v - u) (ν.map w) by rw [hw.map_eq]; exact hi.1)
      rw [hw.map_eq, integral_sub' hv hu, hev, heu] at he
      exact he.symm.trans_lt hm
    filter_upwards [hP,hw.quasiMeasurePreserving.ae hau,hw.quasiMeasurePreserving.ae hbv]
      with s hs h1 h2
    obtain ⟨a,ha₁,ha₂,ha₃⟩ := h1.2
    obtain ⟨b,hb₁,hb₂,hb₃⟩ := h2.1
    obtain ⟨hab,hr⟩ := hR s a b hs ha₂ hb₂ ha₁ hb₁
    have he : f b - f a ≤ v (w s) - u (w s) := sub_le_sub hb₃ ha₃
    exact ⟨(sub_nonneg.mpr hab).trans he, _, _, he, hr⟩
  filter_upwards [small_witness_ae
    (R := fun s t => ∃ x y, y - x ≤ t ∧ R s x y) hh] with s hs ε hε
  obtain ⟨_,ht,x,y,hxy,hr⟩ := hs ε hε
  exact ⟨x,y,hxy.trans_lt ht,hr⟩

end LPP.Directional
