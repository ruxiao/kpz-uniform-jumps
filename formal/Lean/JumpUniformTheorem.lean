import JumpUniformProcess
import JumpUniformStretched

set_option maxHeartbeats 1500000
noncomputable section
open Classical MeasureTheory Set Real LPP.Stationary LPP.Directional LPP.Shape LPP.Landscape LPP.Profile
namespace KpzJumpAudit.FiniteLPP

open LPP

/-- Local jump theorem for iid Uniform vertex weights. There is a single
family of actual Busemann limits and jointly measurable right versions.
The spatial increments solve the profile recursion simultaneously.
The three tail bounds count the discontinuities themselves, endpoints
included. Single-site constants are uniform over all lattice sites.
The two pair bounds allow constants depending on the fixed pair.

Slope and direction are oppositely ordered. The two right versions
coincide at each deterministic corresponding parameter almost surely,
without an assertion of simultaneous agreement at random jumps. -/
theorem uniform_jump_theorem :
    ∃ F : UniformBusemannFamily,
    (∀ x : LPP.Site, Measurable (fun p : Environment × ℝ => F.JRight x p.1 p.2)) ∧
    (∀ x d, (fun ω => F.JRight x ω d) =ᵐ[iid uniformWeights] F.J x d) ∧
    (∀ x d, ∀ᵐ ω ∂iid uniformWeights, ContinuousAt (F.JRight x ω) d) ∧
    (∀ᵐ ω ∂iid uniformWeights, ∀ x, LocalJumpStep (F.JRight x ω)) ∧
    (∀ᵐ ω ∂iid uniformWeights, ∀ d, ProfileRecursion F.profileRight ω d) ∧
    (∀ (a b : ℝ), a ≤ b →
      ∃ C γ β : ℝ, 0 < C ∧ 0 < γ ∧ 0 < β ∧ ∀ x : LPP.Site,
        (∀ t : ℝ, 0 ≤ t → (iid uniformWeights).real
          {ω | t ≤ ((jumpPoints (F.JRight x ω) a b).ncard : ℝ)} ≤ C * exp (-γ*t^β)) ∧
        ∀ q : ℝ, 0 ≤ q → Integrable
          (fun ω => ((jumpPoints (F.JRight x ω) a b).ncard : ℝ)^q) (iid uniformWeights)) ∧
    (∀ (a b : ℝ), a ≤ b → ∀ x y : LPP.Site,
      ∃ C γ β : ℝ, 0 < C ∧ 0 < γ ∧ 0 < β ∧
        (∀ t : ℝ, 0 ≤ t → (iid uniformWeights).real
          {ω | t ≤ ((jumpPoints (fun d => F.slopeRight d ω x y) a b).ncard:ℝ)}
          ≤ C * Real.exp (-γ*t^β)) ∧
        ∀ q : ℝ, 0 ≤ q → Integrable
          (fun ω => ((jumpPoints (fun d => F.slopeRight d ω x y) a b).ncard:ℝ)^q)
          (iid uniformWeights)) ∧
    (∀ (a b : InteriorDirection), a ≤ b → ∀ x y : LPP.Site,
      ∃ C γ β : ℝ, 0 < C ∧ 0 < γ ∧ 0 < β ∧
        (∀ t : ℝ, 0 ≤ t → (iid uniformWeights).real
          {ω | t ≤ ({v ∈ Icc a b | ¬ContinuousAt (fun w => F.directionRight w ω x y) v}.ncard:ℝ)}
          ≤ C * Real.exp (-γ*t^β)) ∧
        ∀ q : ℝ, 0 ≤ q → Integrable
          (fun ω => ({v ∈ Icc a b | ¬ContinuousAt (fun w => F.directionRight w ω x y) v}.ncard:ℝ)^q)
          (iid uniformWeights)) ∧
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
  have hg := F.uniform_grid_stretched
  exact ⟨F,F.JRight_measurable,F.JRight_eq,F.JRight_continuousAt,F.JRight_step,
    F.profileRight_update,fun _ _ h => F.JRight_actual_stretched h,
    fun _ _ h => F.slopeRight_stretched_of_grid hg h,
    fun _ _ h => F.directionRight_stretched_of_grid hg h,F.pair_jump_theorem⟩

#print axioms uniform_common_characteristic_visitor_bound
#print axioms uniform_joint_visitor_compact
#print axioms uniform_local_birth_bound
#print axioms uniform_birth_grid_power
#print axioms uniform_birth_grid_estimate
#print axioms uniform_age_grid_tail
#print axioms UniformBusemannFamily.JRight_pure_jump
#print axioms UniformBusemannFamily.JRight_jump_mass
#print axioms uniform_jump_theorem
end KpzJumpAudit.FiniteLPP
