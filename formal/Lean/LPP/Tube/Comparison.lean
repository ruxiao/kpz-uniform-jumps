module

public import LPP.Tube.Iteration
public import LPP.Tube.BandLimit
public import LPP.Tube.Jensen
public import LPP.Tube.LengthComparison
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Proposition 3.5, pp. 43–48 -/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace LPP.Tube
open Shape LowerTail

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p₀ p₁ : ℝ}

theorem band_bound (hμ : ConditionB μ) (hp₀ : (∫ x, x ∂μ) < p₀) (hI : p₀ ≤ p₁) :
    ∃ C : ℝ, 0 < C ∧
      ∀ p ∈ Icc p₀ p₁, ∀ {m : ℤ} (hm : 0 < m) {A : ℝ}, costScale μ p hm ≤ A →
        ∀ x : ℝ, 0 ≤ x →
          |(m : ℝ) * x - firstMin μ p hm| ≤
            C * widthAt μ p hm A * (1 + m * deficit μ p x / A) := by
  obtain ⟨θ,c,hθ,hc,hu⟩ := uniform_deviation hμ hp₀ hI
  obtain ⟨R,_,hν⟩ := exists_outerSlope_bound hμ hp₀
  let δ := θ*c/2
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨K,hK,hs⟩ := exists_tsum_exp_int hδ
  let B := Real.exp (2*δ*R)*(restBound*12)
  let C := max 1 (K*B)
  have hC : 1 ≤ C := le_max_left ..
  refine ⟨jensenConstant θ δ C,jensenConstant_pos hθ hδ C,?_⟩
  intro p hp m hm A hA
  have hp' := hp₀.trans_le hp.1
  have hw := widthAt_pos hμ hp' hA
  have ha := (costScale_pos hμ hp' hm).trans_le hA
  have hcut := (hu p hp hm hA).2
  rw [← show 2*δ = θ*c by unfold δ; ring] at hcut
  have hb := strip_first_mean hm hw hδ.le (hν p hp.1 hm) hcut
  refine band_bound_of_finite hμ ?_
  intro k hk
  exact jensen_endpoint hμ hp' hm hk hw hA hδ hC
    (endpoint_exp_le hm hw (div_pos hθ ha).le hδ.le hK
      (show K*B ≤ C from le_max_right ..) hC hs hb k hk)

/-- Formulas (3.15) and (3.17), uniform for all contacts of the label. -/
theorem contact_estimates (hμ : ConditionB μ) (hp₀ : (∫ x, x ∂μ) < p₀) (hI : p₀ ≤ p₁) :
    ∃ B c C : ℝ, 0 < B ∧ 0 < c ∧ 0 < C ∧
    ∀ p ∈ Icc p₀ p₁, ∀ {m : ℤ} (hm : 0 < m) {A : ℝ}, costScale μ p hm ≤ A →
      let w := widthAt μ p hm A
      (w : ℝ) ≤ B * ((m:ℝ) * sublevelLength μ p (A/m)) ∧
      (m:ℝ) * sublevelLength μ p (A/m) ≤ B * w ∧
      ∀ ρ ∈ contacts μ p, |(firstMin μ p hm : ℝ) - m*ρ| ≤ B*w ∧
        ∀ γ z : ℝ, 0 ≤ z → (iid μ).real (deviation m ρ γ w p (price μ p) A c z) ≤
          C * Real.exp (-c*z) := by
  obtain ⟨L,hL,hd⟩ := band_bound hμ hp₀ hI
  obtain ⟨B,hB,hb⟩ := length_comparison_of_bound hμ hp₀ hI hL hd
  obtain ⟨_,c,_,hc,hu⟩ := uniform_deviation hμ hp₀ hI
  refine ⟨B,c,transferConstant B c (12*restBound),hB,hc,transferConstant_pos ..,?_⟩
  intro p hp m hm A hA w
  obtain ⟨hw,hl,hr⟩ := hb p hp hm hA
  refine ⟨hw,hl,?_⟩
  intro ρ hρ
  have hv : 0 < w := widthAt_pos hμ (hp₀.trans_le hp.1) hA
  refine ⟨hr ρ hρ, deviation_transfer hm hv hc ?_ (hu p hp hm hA).1⟩
  rw [outerSlope, mul_div_cancel₀ _ (Int.cast_pos.mpr hm).ne']
  exact hr ρ hρ

end LPP.Tube
