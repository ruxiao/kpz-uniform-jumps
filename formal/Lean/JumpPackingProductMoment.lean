import JumpPackingMoment
import JumpPackingTailPolynomial

noncomputable section
open Classical MeasureTheory Set Finset
namespace KpzJumpAudit
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Uniform moments of each outer packing imply moments of the
middle restriction count. AM-GM avoids any independence hypothesis. -/
theorem packing_product_moment (p : ℕ) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (D X Y : Ω→ℕ) (hD : Measurable D) (hX : Measurable X) (hY : Measurable Y)
    (M : ℕ) (hmax : ∀ s,D s≤M ∧ X s≤M ∧ Y s≤M)
    (hprod : ∀ᵐ s ∂μ,D s≤X s*Y s) :
    (∫ s,(D s:ℝ)^p ∂μ)≤
      ((∫ s,(X s:ℝ)^(2*p) ∂μ)+(∫ s,(Y s:ℝ)^(2*p) ∂μ))/2 := by
  have inte (F : Ω→ℕ) (hF : Measurable F) (hM : ∀ s,F s≤M) (q : ℕ) :
      Integrable (fun s=>(F s:ℝ)^q) μ := by
    refine Integrable.mono' (integrable_const ((M:ℝ)^q))
      ((measurable_of_countable (fun j : ℕ=>(j:ℝ)^q)).comp hF).aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun s=>by
      change ‖(F s:ℝ)^q‖≤(M:ℝ)^q
      rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hM s) _
  have hDi := inte D hD (fun s=>(hmax s).1) p
  have hXi := inte X hX (fun s=>(hmax s).2.1) (2*p)
  have hYi := inte Y hY (fun s=>(hmax s).2.2) (2*p)
  have hle : ∀ᵐ s ∂μ,(D s:ℝ)^p≤((X s:ℝ)^(2*p)+(Y s:ℝ)^(2*p))/2 := by
    filter_upwards [hprod] with s hs
    have H : (D s:ℝ)^p≤((X s:ℝ)*(Y s:ℝ))^p :=
      pow_le_pow_left₀ (by positivity) (by exact_mod_cast hs) _
    rw [mul_pow] at H
    rw [show 2*p=p*2 by omega,pow_mul,pow_mul]
    nlinarith only [H,sq_nonneg ((X s:ℝ)^p-(Y s:ℝ)^p)]
  have h := integral_mono_ae hDi ((hXi.add hYi).div_const 2) hle
  rw [integral_div] at h
  change (∫ s,(D s:ℝ)^p ∂μ)≤(∫ s,(X s:ℝ)^(2*p)+(Y s:ℝ)^(2*p) ∂μ)/2 at h
  rw [integral_add hXi hYi] at h
  exact h

/-- Arbitrary integer moments with a uniform bound independent of
the finite ambient cap. This is the exact l^10 packing-tail scale. -/
theorem packing_stretched_tail_moments (p : ℕ) (γ C δ : ℝ) (hγ : 0<γ) (hC : 0≤C)
    (hδ : 0<δ) (hδ' : δ<1) (Q L : ℕ) (hQ : 0<Q) :
    ∃ K : ℝ,0≤K ∧ ∀ (μ : Measure Ω) [IsProbabilityMeasure μ]
      (D : Ω→ℕ) (hD : Measurable D) (M : ℕ) (hmax : ∀ s,D s≤M),
      (∀ l≥L, μ.real {s | l^10≤D s}≤C*Real.exp (-γ*Real.sqrt (l:ℝ))+(Q:ℝ)*(l:ℝ)^9*δ^(l/Q))→
      (∫ s,(D s:ℝ)^p ∂μ)≤K := by
  obtain ⟨B,hB,HB⟩ := packing_tail_polynomial (10*p+2) γ C δ hγ hC hδ hδ' Q hQ
  let l₀ := max L (2*Q)
  have hl₀ : 0<l₀ := by unfold l₀;omega
  refine ⟨(l₀:ℝ)^(10*p)+(2:ℝ)^(10*p)*B*(∑' j : ℕ,((j:ℝ)^2)⁻¹),by positivity,?_⟩
  intro μ inst D hD M hmax HT
  apply bounded_packing_moment p μ D hD M l₀ hl₀ hmax B hB
  intro j hj
  exact (HT j ((le_max_left _ _).trans hj)).trans (HB j ((le_max_right _ _).trans hj))

#print axioms packing_product_moment
#print axioms packing_stretched_tail_moments
end KpzJumpAudit
