import JumpTailMean
import JumpWidth
import JumpScaleAdd

noncomputable section
open MeasureTheory Set LPP.Shape
namespace KpzJumpAudit.FiniteLPP

/-- The actual preferred endpoint at every shorter duration h≤T
has a lower tail at the larger scale A_T. This is the lower-bound
input for both the free and stationary-initialized terminal maximum
in §14.2. -/
theorem conditionB_preferred_lower_at_scale (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : LPP.ConditionB μ) (d : ℝ) :
    ∃ γ : ℝ,0<γ ∧ ∀ T h : ℕ,h≤T → ∀ z : ℝ,0≤z →
      let b := LPP.Landscape.intercept (simplex μ) d
      let A := timeScale T (μ : Measure ℝᵒᵈ) b d
      (Measure.infinitePi (fun _ : Site h => (μ : Measure ℝᵒᵈ))).real
        {ω | endpointScore (preferredY h (μ : Measure ℝᵒᵈ) b d) ω b d ≤ -z*A} ≤
          Real.exp (1/2)*Real.exp (-γ*z) := by
  letI hd : IsProbabilityMeasure (μ : Measure ℝᵒᵈ) := inferInstanceAs (IsProbabilityMeasure μ)
  let b := LPP.Landscape.intercept (simplex μ) d
  let γ := 1/(32*(23+|b|+|d|))
  have hγ : 0<γ := by unfold γ;positivity
  refine ⟨γ,hγ,?_⟩
  intro T h hh z hz
  let A := timeScale T (μ : Measure ℝᵒᵈ) b d
  let A' := timeScale h (μ : Measure ℝᵒᵈ) b d
  let y := preferredY h (μ : Measure ℝᵒᵈ) b d
  have hA : 0<A := (by norm_num : (0:ℝ)<1).trans_le (timeScale_ge_one T _ b d)
  have hA' : 0<A' := (by norm_num : (0:ℝ)<1).trans_le (timeScale_ge_one h _ b d)
  have hAA : A'≤A := timeScale_mono _ b d hh
  have hμ' : ∀ᵐ w ∂(μ : Measure ℝᵒᵈ),0≤OrderDual.ofDual w ∧ OrderDual.ofDual w≤1 := by
    change ∀ᵐ w ∂μ,w∈Icc (0:ℝ) 1
    rw [←hμ.support];exact Measure.support_mem_ae
  have hm : endpointNegMean h y (μ : Measure ℝᵒᵈ) b d≤A := by
    exact (preferredY_spec h (μ : Measure ℝᵒᵈ) b d).le.trans ((preferred_le_timeScale_sub T h hh (μ : Measure ℝᵒᵈ) b d).trans (by linarith))
  have hgood := @preferred_half_of_mean h y (μ : Measure ℝᵒᵈ) hd hμ' b d A hA hm
  have H := conditionB_slope_lower_tail y μ hμ d (2*A) (1/2) (z*A)
    (by positivity) (by norm_num) (by positivity) hgood
  change (Measure.infinitePi (fun _ : Site h => (μ : Measure ℝᵒᵈ))).real
    {ω | endpointScore y ω b d≤ -(z*A)}≤
    Real.exp (1/2-(z*A)/(4*(23+|b|+|d|)*(2*A/(1/2)+A'/(1/2)^2))) at H
  have hden : 4*(23+|b|+|d|)*(2*A/(1/2)+A'/(1/2)^2)≤32*(23+|b|+|d|)*A := by
    norm_num
    nlinarith only [mul_le_mul_of_nonneg_left hAA (show 0≤23+|b|+|d| by positivity)]
  have hlow : γ*z≤z*A/(4*(23+|b|+|d|)*(2*A/(1/2)+A'/(1/2)^2)) := by
    have hpos : 0<4*(23+|b|+|d|)*(2*A/(1/2)+A'/(1/2)^2) := by positivity
    rw [show γ*z=z*A/(32*(23+|b|+|d|)*A) by unfold γ;field_simp]
    exact div_le_div_of_nonneg_left (by positivity) hpos hden
  have HH := H.trans (Real.exp_le_exp.mpr (by linarith only [hlow] : 1/2-_≤1/2-γ*z))
  rw [sub_eq_add_neg,Real.exp_add,←neg_mul] at HH
  simpa only [neg_mul] using HH

#print axioms conditionB_preferred_lower_at_scale
end KpzJumpAudit.FiniteLPP
