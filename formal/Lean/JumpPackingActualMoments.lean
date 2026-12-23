import JumpPackingActualCount
import JumpPackingProductMoment

noncomputable section
open Classical MeasureTheory Set
namespace KpzJumpAudit.FiniteLPP

/-- Uniform moment bound for actual finite slab packings. The
constant is independent of box size, number of candidate paths,
eligibility law and slab length, as long as the common tail holds.
Combined with the previous deterministic two-packing inequality
this also bounds middle-restriction moments. -/
theorem slabPackingCount_uniform_moments (p : ℕ)
    (γ C δ : ℝ) (hγ : 0<γ) (hC : 0≤C) (hδ : 0<δ) (hδ' : δ<1)
    (Q L : ℕ) (hQ : 0<Q) :
    ∃ K : ℝ,0≤K ∧ ∀ (N n u : ℕ) (F : Finset (SlabPath N n u))
      (E : SlabPath N n u→Set (Site N→ℝᵒᵈ)) (hE : ∀ j,MeasurableSet (E j)),
      (∀ l≥L,(Measure.infinitePi (fun _ : Site N=>(LPP.uniformWeights:Measure ℝᵒᵈ))).real
          {ω | l^10≤slabPackingCount F E ω}≤C*Real.exp (-γ*Real.sqrt (l:ℝ))+(Q:ℝ)*(l:ℝ)^9*δ^(l/Q))→
      (∫ ω,(slabPackingCount F E ω:ℝ)^p ∂(Measure.infinitePi (fun _ : Site N=>(LPP.uniformWeights:Measure ℝᵒᵈ))))≤K := by
  obtain ⟨B,hB,HB⟩ := packing_tail_polynomial (10*p+2) γ C δ hγ hC hδ hδ' Q hQ
  let l₀ := max L (2*Q)
  have hl₀ : 0<l₀ := by unfold l₀;omega
  refine ⟨(l₀:ℝ)^(10*p)+(2:ℝ)^(10*p)*B*(∑' j : ℕ,((j:ℝ)^2)⁻¹),by positivity,?_⟩
  intro N n u F E hE HT
  let μ := Measure.infinitePi (fun _ : Site N=>(LPP.uniformWeights:Measure ℝᵒᵈ))
  letI hd : IsProbabilityMeasure (LPP.uniformWeights:Measure ℝᵒᵈ) := inferInstanceAs (IsProbabilityMeasure LPP.uniformWeights)
  letI : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi (fun _ : Site N=>(LPP.uniformWeights:Measure ℝᵒᵈ))))
  apply bounded_packing_moment p μ (slabPackingCount F E) (slabPackingCount_measurable F E hE) F.card l₀ hl₀ (slabPackingCount_le F E) B hB
  intro j hj
  exact (HT j ((le_max_left _ _).trans hj)).trans (HB j ((le_max_right _ _).trans hj))

#print axioms slabPackingCount_uniform_moments
end KpzJumpAudit.FiniteLPP
