module

public import LPP.Tube.Selected
public import LPP.Tube.Geometry
public import LPP.LowerTail.Outer
import Mathlib.Tactic.Linarith

/-! # Deterministic subfamilies of a tube and their outer connections, pp. 45–46 -/

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace LPP.Tube
open LowerTail Shape

def lowerSite (m : ℤ) (K : ℕ) (a γ : ℝ) : Site :=
  (lowerOuterColumn γ K a, -(K*m))

def upperSite (m : ℤ) (ν : ℝ) (K : ℕ) (a γ : ℝ) : Site :=
  (upperOuterColumn γ m ν K a, (2+(K:ℤ))*m-1)

def position (ν : ℝ) (v : Site) := (v.1 : ℝ) - ν * v.2

structure OuterRows (μ : Measure ℝ) [IsProbabilityMeasure μ] (p : ℝ)
    (m : ℤ) (ν : ℝ) (w K : ℕ) (a A R C : ℝ) : Prop where
  lower : ∀ (x r : ℤ) (γ : ℝ), 0 ≤ r → r ≤ 2*m → |(x:ℝ) - ν*r - γ| ≤ R*w →
    ∃ h : lowerSite m K a γ ≤ (x,r-1),
      (∫ ω, (rowValue ω p (price μ p) h)⁻ ∂iid μ) ≤ C*A
  upper : ∀ (y s : ℤ) (γ : ℝ), 0 ≤ s → s ≤ 2*m → |(y:ℝ) - ν*((s-1:ℤ):ℝ) - γ| ≤ R*w →
    ∃ h : ((y,s) : Site) ≤ upperSite m ν K a γ,
      (∫ ω, (rowValue ω p (price μ p) h)⁻ ∂iid μ) ≤ C*A

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {m : ℤ} {w K : ℕ}
  {p ν γ D a A R C H : ℝ} {E : Set Piece}

/-- The same pair of exterior rows for every subfamily and threshold. -/
theorem OuterRows.connect (o : OuterRows μ p m ν w K a A R C)
    (hμ : ConditionB μ) (ha : 0 < A) (hH : 0 < H)
    (hE : E ⊆ pieces (tube m ν γ D w)) (h T : ℝ) (l u : E → ℝ)
    (hl : ∀ b : E, |position ν b.val.start - l b| ≤ R*w)
    (hu : ∀ b : E, |position ν b.val.finish - u b| ≤ R*w) :
    let η := (iid μ).real (above E p (price μ p) h)
    η - η^2 - 2*(C/H)*η ≤
      (iid μ).real (above (pieces (tube m ν γ D w)) p (price μ p) T) +
      (iid μ).real {ω | ∃ b c : E,
        ∃ k : lowerSite m K a (l b) ≤ upperSite m ν K a (u c),
        2*h-T-2*(H*A) < rowValue ω p (price μ p) k} := by
  have h₁ (b : E) : ∃ k : lowerSite m K a (l b) ≤ south b.val.start,
      (∫ ω, (rowValue ω p (price μ p) k)⁻ ∂iid μ) ≤ C*A := by
    obtain ⟨hr,hr',_⟩ := hE b.property _ b.val.path.visits_start
    exact o.lower _ _ _ hr hr'.le (hl b)
  have h₂ (b : E) : ∃ k : north b.val.finish ≤ upperSite m ν K a (u b),
      (∫ ω, (rowValue ω p (price μ p) k)⁻ ∂iid μ) ≤ C*A := by
    obtain ⟨hr,hr',_⟩ := hE b.property _ b.val.path.visits_end
    refine o.upper _ (b.val.finish.2+1) _ (by omega) (by omega) ?_
    simpa only [add_sub_cancel_right, position] using hu b
  choose k₁ hk₁ using h₁
  choose k₂ hk₂ using h₂
  have hf := (pieces_finite (tube_finite m ν γ D w)).subset hE
  exact selected_connections hμ hf hE ha hH h T _ _ k₁ k₂ hk₁ hk₂

end LPP.Tube
