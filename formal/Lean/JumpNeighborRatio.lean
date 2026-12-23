import Mathlib.Tactic

noncomputable section
namespace KpzJumpAudit

/-- Width comparability from one-sided amplitude comparison used in
both directions, the second only in the regime Wd ≤ We. -/
theorem neighbor_width_ratio (Ad Ae Wd We C₂ C₃ k : ℝ)
    (hAd:0<Ad) (hAe:0<Ae) (h₂:0<C₂) (h₃:0<C₃) (hk:0<k)
    (hd₂:Ad^2≤C₂*Wd) (he₂:Ae^2≤C₂*We)
    (hd₃:Wd≤C₃*Ad^2) (he₃:We≤C₃*Ae^2)
    (hlo:k*Ad≤Ae) (hhi:Wd≤We→k*Ae≤Ad) :
    k^2/(C₂*C₃)*Wd≤We ∧ We≤max 1 (C₂*C₃/k^2)*Wd := by
  have hd:0<Wd := pos_of_mul_pos_right ((sq_pos_of_pos hAd).trans_le hd₂) h₂.le
  have he:0<We := pos_of_mul_pos_right ((sq_pos_of_pos hAe).trans_le he₂) h₂.le
  have hsql := pow_le_pow_left₀ (by positivity : 0≤k*Ad) hlo 2
  constructor
    -- Move the denominator past Wd by exact field algebra.
  · rw [show k^2/(C₂*C₃)*Wd=k^2*Wd/(C₂*C₃) by ring]
    apply (div_le_iff₀ (by positivity : 0<C₂*C₃)).2
    have H₁ := mul_le_mul_of_nonneg_left hd₃ (sq_nonneg k)
    have H₂ := mul_le_mul_of_nonneg_left (hsql.trans he₂) h₃.le
    nlinarith only [H₁,H₂]
  · by_cases h:Wd≤We
    · have hsq := pow_le_pow_left₀ (by positivity : 0≤k*Ae) (hhi h) 2
      have H₁ := mul_le_mul_of_nonneg_left he₃ (sq_nonneg k)
      have H₂ := mul_le_mul_of_nonneg_left (hsq.trans hd₂) h₃.le
      have H : We≤(C₂*C₃/k^2)*Wd := by
        rw [show C₂*C₃/k^2*Wd=C₂*C₃*Wd/k^2 by ring]
        apply (le_div_iff₀ (sq_pos_of_pos hk)).2
        nlinarith only [H₁,H₂]
      exact H.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hd.le)
    · exact (le_of_lt (lt_of_not_ge h)).trans (by simpa using mul_le_mul_of_nonneg_right (le_max_left 1 (C₂*C₃/k^2)) hd.le)

#print axioms neighbor_width_ratio
end KpzJumpAudit
