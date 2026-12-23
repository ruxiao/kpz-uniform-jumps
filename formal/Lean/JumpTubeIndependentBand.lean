import JumpTubeIndependentDyadic
import JumpTubeGridSumDef

noncomputable section
open Classical MeasureTheory Set LPP.Stationary
namespace KpzJumpAudit.FiniteLPP

/-- Tail budget inside one dyadic amplitude band. The real threshold is
uniform over the age, the disjoint family and the selected band. -/
def TubeBandTail {a b Bm : ℝ} (f : ∀ d : Icc a b, UniformTilt Bm d) (c : ℝ) : Prop :=
  ∃ (p₀ r : ℕ) (D : ℝ), 0 < D ∧ ∀ p : ℕ, p₀ ≤ p → ∀ m : ℕ, 2 ≤ m → m ≤ 2^p →
    ∀ {J : Type} [Fintype J] (lo hi : J → Icc a b),
    (∀ j, lo j ≤ hi j) → (∀ i j, i ≠ j → hi i ≤ lo j ∨ hi j ≤ lo i) →
    ∀ L : ℕ, ∀ G : TubeDyadicGroups c m L lo hi, ∀ t, (G.N t : ℝ) ≤ Real.exp (2*(p:ℝ)) →
    (LPP.iid LPP.uniformWeights).real {ω | D*((p:ℝ)+1)^r ≤
      ∑ i, (((G.S t i).filter fun j =>
        ω ∈ ageWindow (f (lo j)).B (f (hi j)).B (2*m) (4*m)).card : ℝ)} ≤
          3*Real.exp (-(p:ℝ))

#print axioms TubeBandTail
end KpzJumpAudit.FiniteLPP
