module

public import LPP.Tube.Basic
public import LPP.Tube.Selection
import Mathlib.Tactic.Linarith

/-!
# Selecting two intersecting pieces, p. 45

The two selected pieces need not coincide. Remove the two connection failures
and the event of disjoint successes. Every remaining success gives a pair
with a common vertex and both required connections.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace LPP.Tube

theorem Piece.onRows_score (a : Piece) (p q h : ℝ) :
    OnRows (fun z => a.start.2 ≤ z ∧ z ≤ a.finish.2) {ω | h < a.score ω p q} := by
  let T := a.test p q h
  intro ω η he
  have hv (v : Site) (hm : v ∈ T.test.sites) : ω v = η v := by
    obtain ⟨u, w, _⟩ := (T.visits_iff v).mpr hm
    exact he v ⟨u.le.2, w.le.2⟩
  exact ⟨fun hω => T.test.certifies ω hω η fun v hm => (hv v hm).symm,
    fun hη => T.test.certifies η hη ω hv⟩

/-- The intersecting pair after excluding failed outer connections. Here
`δ` bounds each failure probability, typically by Markov's inequality. -/
theorem piece_selection {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {A : Set Piece} (hA : A.Finite) (p q h : ℝ) (B₁ B₂ : A → Set (Site → ℝ)) {δ : ℝ}
    (hm₁ : ∀ a, MeasurableSet (B₁ a))
    (hr₁ : ∀ a, OnRows (fun z => z < a.val.start.2) (B₁ a))
    (hp₁ : ∀ a, (iid μ).real (B₁ a) ≤ δ)
    (hm₂ : ∀ a, MeasurableSet (B₂ a))
    (hr₂ : ∀ a, OnRows (fun z => a.val.finish.2 < z) (B₂ a))
    (hp₂ : ∀ a, (iid μ).real (B₂ a) ≤ δ) :
    (iid μ).real (above A p q h) - ((iid μ).real (above A p q h)) ^ 2 -
      2 * δ * (iid μ).real (above A p q h) ≤
    (iid μ).real {ω | ∃ a b : A, h < a.val.score ω p q ∧ h < b.val.score ω p q ∧
      ¬ a.val.separate b.val ∧ ω ∉ B₁ a ∧ ω ∉ B₂ b} := by
  let _ := hA.to_subtype
  let s (a : A) := a.val.start.2
  let t (a : A) := a.val.finish.2
  let E (a : A) := {ω | h < a.val.score ω p q}
  let D₁ := {ω | ∃ a, ω ∈ latest s E a ∧ ω ∈ B₁ a}
  let D₂ := {ω | ∃ a, ω ∈ earliest t E a ∧ ω ∈ B₂ a}
  let G := {ω | ∃ a b : A, h < a.val.score ω p q ∧ h < b.val.score ω p q ∧
    ¬ a.val.separate b.val ∧ ω ∉ B₁ a ∧ ω ∉ B₂ b}
  have hE : (⋃ a, E a) = above A p q h := by
    ext ω
    rw [mem_iUnion]
    exact ⟨fun ⟨a, ha⟩ => ⟨a.val, a.property, ha⟩,
      fun ⟨a, ha, hw⟩ => ⟨⟨a, ha⟩, hw⟩⟩
  have hm (a : A) : MeasurableSet (E a) := (a.val.test p q h).test.measurable
  have hl : (iid μ).real D₁ ≤ δ * (iid μ).real (above A p q h) := by
    rw [← hE]
    exact latest_bad_le (s := s) hm
      (fun a => (a.val.onRows_score p q h).mono (fun _ hz => hz.1)) hm₁ hr₁ hp₁
  have hu : (iid μ).real D₂ ≤ δ * (iid μ).real (above A p q h) := by
    rw [← hE]
    exact earliest_bad_le (t := t) hm
      (fun a => (a.val.onRows_score p q h).mono (fun _ hz => hz.2)) hm₂ hr₂ hp₂
  have hs : above A p q h ⊆ (D₁ ∪ D₂) ∪ (twoAbove A p q h ∪ G) := by
    intro ω hω
    rw [← hE] at hω
    obtain ⟨a, ha, _⟩ := existsUnique_latest s hω
    obtain ⟨b, hb, _⟩ := existsUnique_earliest t hω
    by_cases h₁ : ω ∈ B₁ a
    · exact Or.inl (Or.inl ⟨a, ha, h₁⟩)
    by_cases h₂ : ω ∈ B₂ b
    · exact Or.inl (Or.inr ⟨b, hb, h₂⟩)
    right
    by_cases hd : a.val.separate b.val
    · exact Or.inl ⟨a.val, a.property, b.val, b.property, hd, ha.1, hb.1⟩
    · exact Or.inr ⟨a, b, ha.1, hb.1, hd, h₁, h₂⟩
  have hh := (measureReal_mono (μ := iid μ) hs).trans ((measureReal_union_le _ _).trans
    (add_le_add ((measureReal_union_le _ _).trans (add_le_add hl hu))
      ((measureReal_union_le _ _).trans (add_le_add (twoAbove_le μ A p q h) le_rfl))))
  change _ ≤ (iid μ).real G
  linarith only [hh]

end LPP.Tube
