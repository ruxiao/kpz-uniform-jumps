import JumpAncestorIntegerExpectation
import JumpAncestorTailExpectation
import JumpAncestorTailDecay

noncomputable section
open Classical MeasureTheory Set Real
namespace KpzJumpAudit.FiniteLPP

/-- The exact count-tail form implies a uniform upper inverse-width
bound on the actual survival rate. Constants do not depend on time n
or the finite cardinal cap W(n)+1. -/
theorem survival_upper_from_count_tail_uniform (γ C δ : ℝ) (hγ : 0<γ) (hC : 0≤C) (hδ : 0<δ) (hδ' : δ<1)
    (Q L : ℕ) (hQ : 0<Q) (hL : 2*Q≤L) :
    ∃ K : ℝ,0<K ∧ ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (ρ : Measure AncInput) [IsProbabilityMeasure ρ]
    (hρ : ∀ a : ℤ,MeasurePreserving (inputShift a) ρ ρ) (b d : ℝ)
    (W : ℕ→ℕ),
    (∀ n l : ℕ,0<n→L≤l→
      (ρ.prod (Measure.infinitePi (fun _ : ℕ×ℤ=>μ))).real
        {s | l^10 ≤ integerAncestorCount b d n 0 (W n) s}≤
          C*exp (-γ*√(l:ℝ))+(Q:ℝ)*(l:ℝ)^9*δ^(l/Q)) →
    ∀ n : ℕ,0<n→(W n:ℝ)*iidSurvivalRate μ ρ b d n≤K := by
  obtain ⟨K,hK,HK⟩ := ancestor_tail_polynomial γ C δ hγ hC hδ hδ' Q hQ
  let J := (L:ℝ)^10+1024*K*(∑' j : ℕ,((j:ℝ)^2)⁻¹)
  have hL' : 0<L := by omega
  have hsum : 0≤(∑' j : ℕ,((j:ℝ)^2)⁻¹) := tsum_nonneg fun j=>by positivity
  have hJ : 0<J := by unfold J; positivity
  refine ⟨J,hJ,?_⟩
  intro μ hμ ρ hρprob hρ b d W hTail n hn
  let P := ρ.prod (Measure.infinitePi (fun _ : ℕ×ℤ=>μ))
  let D := integerAncestorCount b d n 0 (W n)
  have hD : Measurable D := integerAncestorCount_measurable b d n (W n)
  have hmax (s : AncState) : D s≤W n+1 := by
    unfold D integerAncestorCount
    exact Finset.card_image_le.trans_eq (by simp)
  have HT (j : ℕ) (hj : L≤j) : P.real {s | j^10≤D s}≤K/(j:ℝ)^12 :=
    (hTail n j hn hj).trans (HK j (hL.trans hj))
  have HB := bounded_count_expectation P D hD (W n+1) L hL' hmax K hK HT
  change (∫ s,(integerAncestorCount b d n 0 (W n) s:ℝ) ∂P)≤J at HB
  rw [iid_integer_ancestor_expectation μ ρ hρ b d n (W n)] at HB
  linarith

#print axioms survival_upper_from_count_tail_uniform
end KpzJumpAudit.FiniteLPP
