import JumpPairMoments
import JumpMarkedGridLifetime

set_option maxHeartbeats 1500000
noncomputable section
open LPP Classical MeasureTheory Set Real LPP.Stationary LPP.Directional LPP.Shape LPP.Landscape LPP.Profile
namespace KpzJumpAudit.FiniteLPP

/-- Jointly measurable right-continuous jump processes for Uniform vertex
last-passage percolation. The probability-one event is simultaneous over
all sites. The integrability assertion is restricted to orders below two. -/
theorem uniform_busemann_jump_process :
    ∃ F : UniformBusemannFamily,
    (∀ x : LPP.Site, Measurable (fun p : Environment × ℝ => F.JRight x p.1 p.2)) ∧
    (∀ x d, (fun ω => F.JRight x ω d) =ᵐ[iid uniformWeights] F.J x d) ∧
    (∀ᵐ ω ∂iid uniformWeights, ∀ x, LocalJumpStep (F.JRight x ω)) ∧
    (∀ (a b : ℝ), a ≤ b → ∀ q : ℝ, 0 ≤ q → q < 2 → ∀ x y,
      Integrable (fun ω => ((jumpPoints (fun d => F.slopeRight d ω x y) a b).ncard:ℝ)^q)
        (iid uniformWeights)) ∧
    (∀ (a b : InteriorDirection), a ≤ b → ∀ q : ℝ, 0 ≤ q → q < 2 → ∀ x y,
      Integrable (fun ω => ({v ∈ Icc a b |
        ¬ContinuousAt (fun w => F.directionRight w ω x y) v}.ncard:ℝ)^q) (iid uniformWeights)) ∧
    (Measurable fun p : Environment × ℝ => F.slopeRight p.2 p.1) ∧
    (Measurable fun p : Environment × InteriorDirection => F.directionRight p.2 p.1) ∧
    (∀ d, BusemannLimit uniformWeights (uniformContact d) (F.slopeRight d) ∧
      F.slopeRight d =ᵐ[iid uniformWeights] F.B d ∧
      ∀ᵐ ω ∂iid uniformWeights, ∀ x y, ContinuousAt (fun t => F.slopeRight t ω x y) d) ∧
    (∀ v : InteriorDirection, BusemannLimit uniformWeights v.val (F.directionRight v) ∧
      F.directionRight v =ᵐ[iid uniformWeights] F.B (deriv (simplex uniformWeights) v.val) ∧
      ∀ᵐ ω ∂iid uniformWeights, ∀ x y, ContinuousAt (fun w => F.directionRight w ω x y) v) ∧
    ∀ᵐ ω ∂iid uniformWeights, PairJumpSample F.directionRight ω ∧
      (∀ x y, LocalJumpStep (fun d => F.slopeRight d ω x y)) ∧
      ∀ d, PairIdentities (F.slopeRight d) ω := by
  obtain ⟨F⟩ := uniformBusemannFamily_nonempty
  exact ⟨F,F.JRight_measurable,F.JRight_eq,F.JRight_step,
    fun _ _ h => F.slopeRight_jump_moment h,
    fun _ _ h => F.directionRight_jump_moment h,F.pair_jump_theorem⟩

#print axioms uniform_busemann_jump_process
#print axioms marked_grid_intensity
#print axioms markedLifetime_jump_intensity
#print axioms UniformBusemannFamily.JRight_jump_power_tail
end KpzJumpAudit.FiniteLPP
