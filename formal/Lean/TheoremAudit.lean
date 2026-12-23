import JumpUniformTheorem

open MeasureTheory Set LPP LPP.Landscape LPP.Stationary LPP.Profile
open KpzJumpAudit KpzJumpAudit.FiniteLPP
set_option autoImplicit false

#check uniform_jump_theorem
#print axioms uniform_jump_theorem
#print axioms uniform_common_characteristic_visitor_bound
#print axioms uniform_joint_visitor_compact
#print axioms uniform_joint_visitor_stretched_tail
#print axioms uniform_local_birth_bound
#print axioms uniform_birth_grid_power
#print axioms uniform_birth_grid_estimate
#print axioms UniformBusemannFamily.JRight_count_eq
#print axioms UniformBusemannFamily.pair_jump_theorem

/- Check the result directly in the convention u(t,x) = H(t,x) - H(t,x-1).
The single family behind the versions is obtained from the main theorem. -/
example :
    ∃ u : ℤ → ℤ → Environment → ℝ → ℝ,
      (∀ t x, Measurable fun p : Environment × ℝ => u t x p.1 p.2) ∧
      (∀ t x a b, Measurable fun ω => jumpCount (u t x ω) a b) ∧
      (∀ d B, BusemannLimit uniformWeights (uniformContact d) B →
        ∀ᵐ ω ∂iid uniformWeights, ∀ t x, u t x ω d =
          H t (actualTiltState B ω) x - H t (actualTiltState B ω) (x-1)) ∧
      (∀ᵐ ω ∂iid uniformWeights, ∀ t x,
        Monotone (u t x ω) ∧ LocalJumpStep (u t x ω) ∧
        ∀ a b, jumpCount (u t x ω) a b = (jumpPoints (u t x ω) a b).ncard) ∧
      (∀ a b : ℝ, a ≤ b → ∃ C γ β : ℝ, 0 < C ∧ 0 < γ ∧ 0 < β ∧
        ∀ t x : ℤ, ∀ z : ℝ, 1 ≤ z →
        (iid uniformWeights).real {ω | z ≤ ((jumpPoints (u t x ω) a b).ncard:ℝ)}
          ≤ C * Real.exp (-γ*z^β)) := by
  obtain ⟨F,_,_,_,hs,_,ht,_⟩ := uniform_jump_theorem
  refine ⟨fun t x => F.profileRight t (x-1),
    fun t x => F.profileRight_measurable t (x-1), fun _ _ => F.JRight_count_measurable _,
    ?_,?_,?_⟩
  · intro d B hb
    filter_upwards [F.profileRight_eq hb] with ω he t x
    simpa only [sub_add_cancel] using he t (x-1)
  · filter_upwards [hs] with ω h t x
    exact ⟨F.JRight_mono _ _, h _, (h _).jumpCount_eq⟩
  · intro a b hab
    obtain ⟨C,γ,β,hC,hγ,hβ,h⟩ := ht a b hab
    exact ⟨C,γ,β,hC,hγ,hβ,fun _ _ z hz => (h _).1 z (zero_le_one.trans hz)⟩
