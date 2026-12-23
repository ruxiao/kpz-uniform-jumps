import JumpTubeAgreementProxy

noncomputable section
open Classical MeasureTheory Set LPP LPP.Stationary LPP.Profile
namespace KpzJumpAudit.FiniteLPP

variable {a b Bm Bm' d₁ d₂ : ℝ} {J : Type*} [Countable J]

/-- The exceptional set in both marginals is independent of the tube,
the times and the spatial cut. Only the two exterior tilts are tested
geometrically. Their moment constant may differ from that of the grid. -/
theorem tubeCompare_null (f : ∀ d : Icc a b, UniformTilt Bm d)
    (lo hi : J → Icc a b) (hord : ∀ j, lo j ≤ hi j)
    (f₁ : UniformTilt Bm' d₁) (f₂ : UniformTilt Bm' d₂)
    (hout : ∀ j, d₁ < (lo j:ℝ) ∧ (hi j:ℝ) < d₂) :
    ∃ bad : Set Environment, (iid uniformWeights).real bad = 0 ∧
      ∀ ω η : Environment, ω ∉ bad → η ∉ bad → ∀ m h : ℕ, h ≤ m →
      ∀ (C : Set LPP.Site) (L U : ℤ), TubeConvex C → EqOn ω η C →
      TubeEnvelopes C f₁.B f₂.B ω (-(h:ℤ)) L U →
      TubeEnvelopes C f₁.B f₂.B η (-(h:ℤ)) L U →
      L ≤ backTrace (fun t => f₁.profile t ω) h 0 (-1) →
      backTrace (fun t => f₂.profile t ω) h 0 0 ≤ U →
      (∃ j, ω ∈ ageWindow (f (lo j)).B (f (hi j)).B (2*m) (4*m)) →
      η ∈ tubeReceiveProxy f lo hi m h L U := by
  obtain ⟨bad,hzero,h⟩ := tube_agreement_proxy f lo hi f₁.buse f₂.buse hord
    (fun j => (hout j).1) (fun j => (hout j).2)
  refine ⟨bad,hzero,?_⟩
  intro ω η hω hη m k hk C L U hc he hC hD hl hu hj
  exact h hk hc he hω hη ⟨hl,hu⟩ hC hD (mem_iUnion.mpr hj)

#print axioms tubeCompare_null
end KpzJumpAudit.FiniteLPP
