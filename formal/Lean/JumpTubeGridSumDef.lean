import JumpAgeWindow

noncomputable section
open Classical MeasureTheory Set LPP.Stationary
namespace KpzJumpAudit.FiniteLPP

/-- Uniform stretched exponential control on one dyadic age window
for a fine disjoint family of tilt intervals. -/
def TubeAgeGridTail {a b Bm : ℝ} (f : ∀ d : Icc a b, UniformTilt Bm d) : Prop :=
  ∃ (p₀ r : ℕ) (D K c : ℝ), 0 < D ∧ 0 < K ∧ 0 < c ∧
    ∀ p : ℕ, p₀ ≤ p → ∀ m : ℕ, 2 ≤ m → m ≤ 2^p →
    ∀ {J : Type} [Fintype J] (lo hi : J → Icc a b),
    (∀ j, lo j ≤ hi j) → (∀ i j, i ≠ j → hi i ≤ lo j ∨ hi j ≤ lo i) →
    (∀ j, (hi j:ℝ) - lo j ≤ 1/((D+1)*2^p)) →
    (LPP.iid LPP.uniformWeights).real {ω | D*((p:ℝ)+1)^r ≤
      ((Finset.univ.filter fun j => ω ∈ ageWindow (f (lo j)).B (f (hi j)).B (2*m) (4*m)).card:ℝ)}
      ≤ K*Real.exp (-c*p)

#print axioms TubeAgeGridTail
end KpzJumpAudit.FiniteLPP
