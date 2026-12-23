import JumpStationaryAncestorBridge
import JumpUniformInterceptDerivative
import JumpCompactInputConstants
import LPP.Profile.Realization

noncomputable section
open Classical MeasureTheory Set LPP.Shape LPP.Landscape LPP.Stationary LPP.Directional LPP.Profile
namespace KpzJumpAudit.FiniteLPP

/-- A single moment constant on a compact family of actual Uniform
recovering laws, with directional convergence at the unique contact.
In particular no arbitrary independent-increment profile is assumed. -/
theorem uniform_stationary_profile_compact (a e : ℝ) (hae : a≤e) :
    ∃ C : ℝ,0<C ∧ ∀ d∈Icc a e,
      ∃ (ν : ProbabilityMeasure State) (B : BusemannField),
      RecoveringLaw (iidLaw LPP.uniformWeights) ν ∧
      DirectionalLimit ν (uniformContact d) ∧
      Represents LPP.uniformWeights (label LPP.uniformWeights d) ν B ∧
      BusemannLimit LPP.uniformWeights (uniformContact d) B ∧
      MaxBound LPP.uniformWeights (label LPP.uniformWeights d) ν C ∧
      (∀ j : ℤ,MeasurePreserving (inputShift j) (centeredProfileLaw ν d) (centeredProfileLaw ν d)) ∧
      (∀ r : ℝ,1≤r→∀ k : ℕ,0<k→
        eLpNorm (fun s : AncInput=>s k) (ENNReal.ofReal r) (centeredProfileLaw ν d)≤
        ENNReal.ofReal (C*r*Real.sqrt (k:ℝ))) := by
  let μ := LPP.uniformWeights
  let hμ := LPP.uniform_conditionB
  obtain ⟨D,D',hD,hD',Hbounds⟩ := compact_slope_plane_bounds μ hμ a e
  obtain ⟨C,hC,Hfield⟩ := directional_field (p₁:=label μ D) hμ (mean_lt_label hμ (-D))
    ((strictMono_label hμ).monotone (by linarith))
  refine ⟨C,hC,?_⟩
  intro d hd
  have hD' := (Hbounds d hd).1
  have hdabs : |d|≤D := by linarith only [hD',abs_nonneg (intercept (simplex μ) d)]
  have hdI := abs_le.mp hdabs
  have hpI : label μ d∈Icc (label μ (-D)) (label μ D) :=
    ⟨(strictMono_label hμ).monotone hdI.1,(strictMono_label hμ).monotone hdI.2⟩
  obtain ⟨ν,B,hν,_,hi,he,_,hl,hr,hm⟩ := Hfield _ hpI
  have hv : uniformContact d∈Ioo (0:ℝ) 1 :=
    (uniformSlopeIso.symm (OrderDual.toDual d)).property
  have hvd : deriv (simplex μ) (uniformContact d)=d :=
    uniformSlopeIso.apply_symm_apply (OrderDual.toDual d)
  have hc : uniformContact d∈simplexContacts μ (LPP.Shape.slope μ (label μ d)) := by
    rw [slope_label hμ]
    have HH := deriv_contact hμ hv ((simplex_regular hμ).1 _ hv)
    change uniformContact d∈simplexContacts μ (deriv (simplex μ) (uniformContact d)) at HH
    rwa [hvd] at HH
  have hlim : DirectionalLimit ν (uniformContact d) := hl.mono fun _ h' => h' _ hc
  exact ⟨ν,B,hν,hlim,hr,hr.limit hc,hm,fun j=>centeredProfile_shift_preserving hν d j,
    centeredProfile_moments hm d (slope_label hμ d)⟩

#print axioms uniform_stationary_profile_compact
end KpzJumpAudit.FiniteLPP
