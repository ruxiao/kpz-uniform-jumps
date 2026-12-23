import JumpBirthTruncation
import JumpActualTiltFamily

noncomputable section
open Classical MeasureTheory Set LPP.Shape LPP.Landscape
namespace KpzJumpAudit.FiniteLPP

def birthScale (m : ℕ) (d : ℝ) : ℝ :=
  timeScale (3*m) (LPP.uniformWeights : Measure ℝᵒᵈ)
    (intercept (simplex LPP.uniformWeights) d) d

def birthWidth (r m : ℕ) (d : ℝ) : ℕ :=
  timeWidth (3*m) (LPP.uniformWeights : Measure ℝᵒᵈ)
    (intercept (simplex LPP.uniformWeights) d) d ((r:ℝ)^4)

variable {a b Bm : ℝ} (f : ∀ d : Icc a b, UniformTilt Bm d)

/-- The local estimate at the natural tilt scale.  Both endpoints must
come from the same family, even if two intervals share an endpoint. -/
def LocalBirthBound (r : ℕ) (ε K : ℝ) : Prop :=
  ∀ m k : ℕ, 0 < m → 2*m ≤ k → ∀ d : Icc a b,
  ∀ {J : Type} [Fintype J] (lo hi : J → Icc a b),
    (∀ j, lo j ≤ hi j) →
    (∀ i j, i ≠ j → hi i ≤ lo j ∨ hi j ≤ lo i) →
    (∀ j, |(lo j:ℝ) - d| ≤ ε * birthScale m d / birthWidth r m d ∧
          |(hi j:ℝ) - d| ≤ ε * birthScale m d / birthWidth r m d) →
    (m:ℝ) * birthWidth r m d *
      (∑ j, (LPP.iid LPP.uniformWeights).real
        (actualBirthSurvival (f (lo j)).B (f (hi j)).B k)) ≤ K

theorem birthScale_ge_one (m : ℕ) (d : ℝ) : 1 ≤ birthScale m d := timeScale_ge_one _ _ _ _

#print axioms birthScale_ge_one
end KpzJumpAudit.FiniteLPP

