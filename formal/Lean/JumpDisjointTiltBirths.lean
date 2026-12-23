import JumpBirthRefinementBudget

noncomputable section
open Classical MeasureTheory Set LPP LPP.Shape LPP.Landscape LPP.Directional LPP.Stationary LPP.Profile
namespace KpzJumpAudit.FiniteLPP

/-- A vertex can be a birth for at most one cell among tilt intervals
with pairwise disjoint interiors. On a shared environment, this is
a pathwise count, not a union over independent draws. -/
theorem ordered_tilt_births_disjoint (d₀ d₁ d₂ d₃ : ℝ)
    (h₀ : d₀≤d₁) (h₁ : d₁≤d₂) (h₂ : d₂≤d₃)
    (B₀ B₁ B₂ B₃ : BusemannField)
    (hB₀ : BusemannLimit uniformWeights (uniformContact d₀) B₀)
    (hB₁ : BusemannLimit uniformWeights (uniformContact d₁) B₁)
    (hB₂ : BusemannLimit uniformWeights (uniformContact d₂) B₂)
    (hB₃ : BusemannLimit uniformWeights (uniformContact d₃) B₃) :
    ∀ᵐ ω ∂iid uniformWeights,∀ t x : ℤ,
      ¬(pairBirth (fun t=>H t (actualTiltState B₀ ω)) (fun t=>H t (actualTiltState B₁ ω)) t x ∧
        pairBirth (fun t=>H t (actualTiltState B₂ ω)) (fun t=>H t (actualTiltState B₃ ω)) t x) := by
  filter_upwards [actual_direction_profile_order (uniform_contact_interior d₁) (uniform_contact_interior d₀)
    (uniform_contact_antitone h₀) hB₁ hB₀,
    actual_direction_profile_order (uniform_contact_interior d₂) (uniform_contact_interior d₁) (uniform_contact_antitone h₁) hB₂ hB₁,
    actual_direction_profile_order (uniform_contact_interior d₃) (uniform_contact_interior d₂) (uniform_contact_antitone h₂) hB₃ hB₂] with ω H₀ H₁ H₂ t x h
  let F := H (t-1) (actualTiltState B₀ ω)
  let G := H (t-1) (actualTiltState B₁ ω)
  let M := H (t-1) (actualTiltState B₂ ω)
  let N := H (t-1) (actualTiltState B₃ ω)
  have ho₀ : rowParent F x≤rowParent G x := rowParent_order F G (fun j=>by
    have K := H₀ (t-1) (j-1);rwa [show j-1+1=j by omega] at K) x
  have ho₁ : rowParent G x≤rowParent M x := rowParent_order G M (fun j=>by
    have K := H₁ (t-1) (j-1);rwa [show j-1+1=j by omega] at K) x
  have ho₂ : rowParent M x≤rowParent N x := rowParent_order M N (fun j=>by
    have K := H₂ (t-1) (j-1);rwa [show j-1+1=j by omega] at K) x
  have ha : rowParent F x≠rowParent G x := h.1
  have hb : rowParent M x≠rowParent N x := h.2
  have hlow (R : Row) : x-1≤rowParent R x := by unfold rowParent;split <;> omega
  have hup (R : Row) : rowParent R x≤x := by unfold rowParent;split <;> omega
  have hF := hlow F
  have hN := hup N
  omega

theorem ordered_surviving_births_disjoint (d₀ d₁ d₂ d₃ : ℝ)
    (h₀ : d₀≤d₁) (h₁ : d₁≤d₂) (h₂ : d₂≤d₃)
    (B₀ B₁ B₂ B₃ : BusemannField)
    (hB₀ : BusemannLimit uniformWeights (uniformContact d₀) B₀)
    (hB₁ : BusemannLimit uniformWeights (uniformContact d₁) B₁)
    (hB₂ : BusemannLimit uniformWeights (uniformContact d₂) B₂)
    (hB₃ : BusemannLimit uniformWeights (uniformContact d₃) B₃) (k l : ℕ) :
    AEDisjoint (iid uniformWeights) (actualBirthSurvival B₀ B₁ k) (actualBirthSurvival B₂ B₃ l) := by
  unfold AEDisjoint
  have h : ∀ᵐ ω ∂iid uniformWeights,¬(ω∈actualBirthSurvival B₀ B₁ k ∩ actualBirthSurvival B₂ B₃ l) := by
    filter_upwards [ordered_tilt_births_disjoint d₀ d₁ d₂ d₃ h₀ h₁ h₂ B₀ B₁ B₂ B₃ hB₀ hB₁ hB₂ hB₃] with ω H
    rintro ⟨hA,hB⟩
    obtain ⟨_,_,_,hb₀⟩ := (actualBirthSurvival_trace B₀ B₁ k ω).mp hA
    obtain ⟨_,_,_,hb₁⟩ := (actualBirthSurvival_trace B₂ B₃ l ω).mp hB
    exact H 0 0 ⟨hb₀,hb₁⟩
  simpa using ae_iff.mp h

#print axioms ordered_tilt_births_disjoint
#print axioms ordered_surviving_births_disjoint
end KpzJumpAudit.FiniteLPP
