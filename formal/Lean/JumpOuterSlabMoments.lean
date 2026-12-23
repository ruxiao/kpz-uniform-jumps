import JumpVisitorTraceCount
import JumpPackingProductMoment

set_option maxHeartbeats 1200000
noncomputable section
open Classical MeasureTheory Set LPP.Stationary LPP.Profile
namespace KpzJumpAudit.FiniteLPP

/-- The ambient cap may depend on the window and on the time. It
appears only in the integrability argument, hence disappears from K. -/
theorem visitorMiddle_moments_window (p : ℕ) (γ C δ : ℝ) (hγ : 0<γ) (hC : 0≤C)
    (hδ : 0<δ) (hδ' : δ<1) (Q l₀ : ℕ) (hQ : 0<Q) :
    ∃ K : ℝ, 0≤K ∧ ∀ (m : ℕ) (v L U : ℝ) {ι : Type*} [Countable ι] {Bm : ℝ}
      (slope : ι → ℝ) (f : ∀ j, UniformTilt Bm (slope j)),
      (∀ u : ℕ, u=0 ∨ u=2*m → ∀ l≥l₀,
        (LPP.iid LPP.uniformWeights).real
          {ω | l^10 ≤ visitorOuter slope f (3*m) u (u+m) v L U ω} ≤
          C*Real.exp (-γ*Real.sqrt (l:ℝ))+(Q:ℝ)*(l:ℝ)^9*δ^(l/Q)) →
      (∫ ω, (visitorMiddle slope f (3*m) m (2*m) v L U ω:ℝ)^p ∂LPP.iid LPP.uniformWeights) ≤ K := by
  obtain ⟨K,hK,hbound⟩ := packing_stretched_tail_moments (Ω := Environment)
    (2*p) γ C δ hγ hC hδ hδ' Q l₀ hQ
  refine ⟨K,hK,?_⟩
  intro m v L U ι inst Bm slope f ht
  let μ := LPP.iid LPP.uniformWeights
  let M := (visitorCandidates (3*m) L U).card
  let D := visitorMiddle slope f (3*m) m (2*m) v L U
  let X := visitorOuter slope f (3*m) 0 m v L U
  let Y := visitorOuter slope f (3*m) (2*m) (3*m) v L U
  have hD : Measurable D := visitorMiddle_measurable slope f _ _ _ _ _ _
  have hX : Measurable X := visitorOuter_measurable slope f _ _ _ _ _ _
  have hY : Measurable Y := visitorOuter_measurable slope f _ _ _ _ _ _
  have hmax (ω : Environment) : D ω≤M ∧ X ω≤M ∧ Y ω≤M :=
    ⟨Finset.card_image_le.trans (Finset.card_le_card (Finset.filter_subset _ _)),
      packingMax_le _ _ _ _, packingMax_le _ _ _ _⟩
  have hp : ∀ᵐ ω ∂μ, D ω ≤ X ω * Y ω :=
    visitorMiddle_le_product slope f (3*m) m (2*m) (by omega) (by omega) v L U
  have hx := hbound μ X hX M (fun ω => (hmax ω).2.1)
    (by simpa only [X,Nat.zero_add] using ht 0 (Or.inl rfl))
  have hy := hbound μ Y hY M (fun ω => (hmax ω).2.2)
    (by simpa only [Y, show 2*m+m=3*m by omega] using ht (2*m) (Or.inr rfl))
  refine (packing_product_moment p μ D X Y hD hX hY M hmax hp).trans ?_
  linarith only [hx,hy]

theorem visitorMiddle_moments (p : ℕ) (γ C δ : ℝ) (hγ : 0<γ) (hC : 0≤C)
    (hδ : 0<δ) (hδ' : δ<1) (Q l₀ : ℕ) (hQ : 0<Q) :
    ∃ K : ℝ, 0≤K ∧ ∀ (m : ℕ) (v W : ℝ) {ι : Type*} [Countable ι] {Bm : ℝ}
      (slope : ι → ℝ) (f : ∀ j, UniformTilt Bm (slope j)),
      (∀ u : ℕ, u=0 ∨ u=2*m → ∀ l≥l₀,
        (LPP.iid LPP.uniformWeights).real
          {ω | l^10 ≤ visitorOuter slope f (3*m) u (u+m) v 0 W ω} ≤
          C*Real.exp (-γ*Real.sqrt (l:ℝ))+(Q:ℝ)*(l:ℝ)^9*δ^(l/Q)) →
      (∫ ω, (visitorMiddle slope f (3*m) m (2*m) v 0 W ω:ℝ)^p ∂LPP.iid LPP.uniformWeights) ≤ K := by
  obtain ⟨K,hK,h⟩ := visitorMiddle_moments_window p γ C δ hγ hC hδ hδ' Q l₀ hQ
  exact ⟨K,hK,fun m v W _ _ _ slope f => h m v 0 W slope f⟩

#print axioms visitorMiddle_moments_window
#print axioms visitorMiddle_moments
end KpzJumpAudit.FiniteLPP
