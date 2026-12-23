import JumpUniformInterceptDerivative
noncomputable section
open Classical MeasureTheory Set LPP.Shape LPP.Landscape
namespace KpzJumpAudit.FiniteLPP

theorem uniform_contact_interior (d : ℝ) : uniformContact d ∈ Ioo (0:ℝ) 1 :=
  (uniformSlopeIso.symm (OrderDual.toDual d)).property

theorem uniform_contact_deriv (d : ℝ) : deriv (simplex LPP.uniformWeights) (uniformContact d)=d :=
  uniformSlopeIso.apply_symm_apply (OrderDual.toDual d)

theorem uniform_contact_deriv_inverse (x : ℝ) (hx : x∈Ioo (0:ℝ) 1) :
    uniformContact (deriv (simplex LPP.uniformWeights) x)=x :=
  congrArg Subtype.val (uniformSlopeIso.symm_apply_apply ⟨x,hx⟩)

#print axioms uniform_contact_interior
#print axioms uniform_contact_deriv
#print axioms uniform_contact_deriv_inverse
end KpzJumpAudit.FiniteLPP
