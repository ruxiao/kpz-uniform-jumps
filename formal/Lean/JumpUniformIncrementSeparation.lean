import JumpUniformSeparationIdentity

noncomputable section
open Classical MeasureTheory Set Filter Topology LPP LPP.Shape LPP.Landscape LPP.Directional LPP.Stationary LPP.Profile
namespace KpzJumpAudit.FiniteLPP

/-- Equation (4.2) in the actual adjacent Busemann increment notation,
for every finite pair of ordered Uniform slopes and every version of
their genuine directional limits. -/
theorem uniform_increment_separation (d e : ℝ) (hde : d≤e)
    (B C : BusemannField)
    (hB : BusemannLimit uniformWeights (uniformContact d) B)
    (hC : BusemannLimit uniformWeights (uniformContact e) C) :
    let f := fun k=>(iid uniformWeights).real (actualBirthSurvival B C k)
    Summable f ∧
      (iid uniformWeights).real {ω | B ω (-(site 0 0)) (-(site (-1) 0))≠
        C ω (-(site 0 0)) (-(site (-1) 0))}=∑' k,f k := by
  have Hsep := uniform_separation_identity d e hde B C hB hC
  have he : {ω | B ω (-(site 0 0)) (-(site (-1) 0))≠
      C ω (-(site 0 0)) (-(site (-1) 0))}=ᵐ[iid uniformWeights]
      {s | actualPairDifference B C s 0 (-1)<actualPairDifference B C s 0 0} := by
    filter_upwards [actual_direction_profile_order (uniform_contact_interior e) (uniform_contact_interior d)
      (uniform_contact_antitone hde) hC hB,
      actualTiltState_J_eq (uniform_contact_interior d) hB,
      actualTiltState_J_eq (uniform_contact_interior e) hC] with ω Ho HB HC
    have h₁ := HB 0 (-1)
    have h₂ := HC 0 (-1)
    have h₃ := Ho 0 (-1)
    rw [show (-1:ℤ)+1=0 by omega] at h₁ h₂ h₃
    change (B ω (-(site 0 0)) (-(site (-1) 0))≠C ω (-(site 0 0)) (-(site (-1) 0))) ↔
      H 0 (actualTiltState C ω) (-1)-H 0 (actualTiltState B ω) (-1)<
        H 0 (actualTiltState C ω) 0-H 0 (actualTiltState B ω) 0
    rw [←h₁,←h₂]
    constructor
    · intro hn
      have hl := lt_of_le_of_ne h₃ hn
      linarith
    · intro hl hn
      linarith
  dsimp only at Hsep ⊢
  rw [measureReal_congr he]
  exact Hsep

#print axioms uniform_increment_separation
end KpzJumpAudit.FiniteLPP
