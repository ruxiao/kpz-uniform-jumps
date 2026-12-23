module

public import LPP.Tube.Link
public import LPP.Tube.SelectionPieces
import Mathlib.Tactic.Linarith

/-! # A successful crossing between two outer rows, p. 45 -/

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace LPP.Tube
open LowerTail

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {S : Set Site} {A : Set Piece}
  {p q C H V : ℝ}

/-- A restricted family of pieces can be used, while the cap is taken on
the entire region. Each connection is allowed to depend on its own piece. -/
theorem selected_connections (hμ : ConditionB μ) (hA : A.Finite) (hsub : A ⊆ pieces S)
    (hV : 0 < V) (hH : 0 < H) (h T : ℝ) (L U : A → Site)
    (hl : ∀ a : A, L a ≤ south a.val.start) (hu : ∀ a : A, north a.val.finish ≤ U a)
    (h₁ : ∀ a, (∫ ω, (rowValue ω p q (hl a))⁻ ∂iid μ) ≤ C*V)
    (h₂ : ∀ a, (∫ ω, (rowValue ω p q (hu a))⁻ ∂iid μ) ≤ C*V) :
    let η := (iid μ).real (above A p q h)
    η - η^2 - 2*(C/H)*η ≤ (iid μ).real (above (pieces S) p q T) +
      (iid μ).real {ω | ∃ a b : A, ∃ k : L a ≤ U b, 2*h-T-2*(H*V) < rowValue ω p q k} := by
  let B₁ (a) := badLink p q (hl a) (H*V)
  let B₂ (a) := badLink p q (hu a) (H*V)
  have hs := piece_selection hA p q h B₁ B₂
    (fun a => measurableSet_badLink ..) (fun a =>
      (onRows_badLink p q (hl a) (H*V)).mono fun z hz => by
        have he := hz.2
        simp only [south] at he
        omega)
    (fun a => badLink_le hμ _ hV hH (h₁ a))
    (fun a => measurableSet_badLink ..) (fun a =>
      (onRows_badLink p q (hu a) (H*V)).mono fun z hz => by
        have he := hz.1
        simp only [north] at he
        omega)
    (fun a => badLink_le hμ _ hV hH (h₂ a))
  refine hs.trans ((measureReal_mono ?_ (measure_ne_top _ _)).trans (measureReal_union_le _ _))
  rintro ω ⟨a,b,ha,hb,hab,hl',hu'⟩
  by_cases hcap : ω ∈ above (pieces S) p q T
  · exact Or.inl hcap
  · refine Or.inr ⟨a,b,?_⟩
    exact exchange_connect (hsub a.property) (hsub b.property) ha hb hab hcap (hl a) (hu b)
      (le_of_not_gt hl') (le_of_not_gt hu')

/-- The probability retained at a level where the tail halves. -/
theorem selection_mass {η δ β u : ℝ} (hη : η ∈ Icc (1/200) (1/100))
    (hδ : δ ≤ 1/16) (hβ : β ≤ η/2) (h : η - η^2 - 2*δ*η ≤ β + u) :
    1/800 ≤ u := by
  have hn : 0 ≤ η := by linarith [hη.1]
  nlinarith [hη.1, mul_le_mul_of_nonneg_right hη.2 hn, mul_le_mul_of_nonneg_right hδ hn]

end LPP.Tube
