import JumpActualWindowMoving
import JumpActualTraceScore
import JumpAncestorWindowProb

noncomputable section
open Classical MeasureTheory Set LPP.Stationary LPP.Profile
namespace KpzJumpAudit.FiniteLPP

/-- Transfer the padded finite winner bounds to the true unrestricted
backward trace; all starts of the terminal window have their complete
backward reachable cone inside the deterministic finite rectangle. -/
theorem actual_window_bound_from_finite {N T i : ℕ} (hTN : T≤N)
    (μ : Measure ℝᵒᵈ) (b d K κ z : ℝ)
    (hpad : i+preferredPos T μ b d+timeWidth T μ b d K+T≤N) (hi : T ≤ i)
    (ω : Environment) (F : ℤ→Row)
    (hF : ∀ t,F t=update (fun i=>ω (-(LPP.site i t))) (F (t-1)))
    (hf : ancestorWindowBound hTN μ b d K κ z hpad (actualRect N ω) (actualWindowInput F d i)) :
    let c := preferredPos T μ b d
    let W := timeWidth T μ b d K
    let A := timeScale T μ b d
    let v := (c:ℝ)/T
    let C := 8+κ
    let R := 2*(C+2)*z/κ+1/2
    ∀ x : ℕ,i+c ≤ x→x ≤ i+c+W→
      (∀ j k : ℕ,j≤T→k≤T→ |((backTrace F (T-j) T x:ℝ)-v*j)-
        ((backTrace F (T-k) T x:ℝ)-v*k)|≤R*W) ∧
      |actualTraceScore ω F b d T T x|/A≤C*z+z+(κ/4)*(R+1) := by
  dsimp only
  intro x hx hx'
  have H := hf x hx hx'
  dsimp only at H
  refine ⟨?_,?_⟩
  · intro j k hj hk
    have HH := H.1 j k hj hk
    rw [actual_window_path_moving N ω F hF b d _ i T x hTN (by omega) (by omega) j hj,
      actual_window_path_moving N ω F hF b d _ i T x hTN (by omega) (by omega) k hk] at HH
    exact HH
  · have HH := H.2
    rw [actual_window_path_score N ω F hF b d i T x hTN (by omega) (by omega)] at HH
    exact HH

#print axioms actual_window_bound_from_finite
end KpzJumpAudit.FiniteLPP
