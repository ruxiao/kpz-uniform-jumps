import JumpUniformTheorem

/- Standalone consequence for Corollary 1.2, in the equivalent process
   formulation of the jump condition. This file does not define a
   Stieltjes measure or invoke the geodesic classification theorem.
   Put it next to the Lean directory in a separate audit directory
   and make the compiled project and Mathlib available via LEAN_PATH. -/
open MeasureTheory Set Filter Topology LPP LPP.Landscape
open KpzJumpAudit KpzJumpAudit.FiniteLPP
set_option autoImplicit false
namespace UniformJumpsReview

/-- In an entire neighborhood of each interior direction the only
possible discontinuity is the center itself. -/
private theorem punctured_continuity {f : InteriorDirection → ℝ}
    (hf : DirectionJumpStep f) (v : InteriorDirection) :
    ∀ᶠ w in 𝓝 v, w ≠ v → ContinuousAt f w := by
  obtain ⟨a, ha⟩ := exists_lt v
  obtain ⟨b, hb⟩ := exists_gt v
  let D := {w ∈ Icc a b | ¬ContinuousAt f w}
  have hD : IsClosed (D \ {v}) := (hf.jumps a b).sdiff.isClosed
  have hN : (D \ {v})ᶜ ∈ 𝓝 v :=
    hD.isOpen_compl.mem_nhds (by simp)
  filter_upwards [Icc_mem_nhds ha hb, hN] with w hw hne
  exact fun hwv => by
    by_contra h
    exact hne ⟨⟨hw,h⟩,hwv⟩

/-- Jointly measurable versions on the original Uniform environment.
For each deterministic direction, the field is an actual limit.
On a single probability-one event the sample statement holds for
every lattice pair and every interior direction. -/
theorem direction_jumps_isolated :
    ∃ G : InteriorDirection → BusemannField,
      (Measurable fun p : (LPP.Site → ℝ) × InteriorDirection => G p.2 p.1) ∧
      (∀ v, BusemannLimit uniformWeights v.val (G v)) ∧
      ∀ᵐ ω ∂iid uniformWeights, ∀ x y : LPP.Site,
        let f : InteriorDirection → ℝ := fun v => G v ω x y
        (∀ v, ContinuousWithinAt f (Ici v) v) ∧
        (∀ v, ∃ c, ∀ᶠ w in 𝓝[<] v, f w = c) ∧
        (∀ a b, {v ∈ Icc a b | ¬ContinuousAt f v}.Finite) ∧
        ∀ v, ∀ᶠ w in 𝓝 v, w ≠ v → ContinuousAt f w := by
  obtain ⟨F, _, _, _, _, _, _, _, _, _, hm, _, hlim, hs⟩ := uniform_jump_theorem
  refine ⟨F.directionRight, hm, fun v => (hlim v).1, ?_⟩
  filter_upwards [hs] with ω hω
  intro x y
  have h := hω.1.steps x y
  exact ⟨h.right_cont, h.left, h.jumps, punctured_continuity h⟩

#check direction_jumps_isolated
#print axioms direction_jumps_isolated
#print axioms uniform_jump_theorem
end UniformJumpsReview

