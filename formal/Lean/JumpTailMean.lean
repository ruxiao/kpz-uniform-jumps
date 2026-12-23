import JumpStripStart
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

noncomputable section
open MeasureTheory Set
namespace KpzJumpAudit.FiniteLPP

/-- Integrate the actual exponential tail, with correct real measure. -/
theorem expectation_from_exponential_tail {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℝ)
    (hi : Integrable X μ) (hn : 0 ≤ᵐ[μ] X) (D : ℝ) (hD : 0 < D)
    (ht : ∀ t > 0, μ.real {x | t ≤ X x} ≤ Real.exp (1/2-t/D)) :
    ∫ x,X x ∂μ ≤ Real.exp (1/2)*D := by
  let tail (t : ℝ) := μ.real {x | t ≤ X x}
  let g (t : ℝ) := Real.exp (1/2)*Real.exp ((-1/D)*t)
  let V := (volume : Measure ℝ).restrict (Ioi 0)
  have hdec : -1/D < 0 := div_neg_of_neg_of_pos (by norm_num) hD
  have hmg : Integrable g V := (integrableOn_exp_mul_Ioi hdec 0).const_mul _
  have hmt : Measurable tail := Antitone.measurable fun s t hst =>
    measureReal_mono (fun x hx => hst.trans hx)
  have hdom : ∀ᵐ t ∂V, tail t ≤ g t := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t hpos
    have he : 1/2-t/D = 1/2+(-1/D)*t := by ring
    exact (ht t hpos).trans_eq (by rw [he,Real.exp_add])
  have htail : Integrable tail V := hmg.mono' hmt.aestronglyMeasurable
    (hdom.mono fun t ht' => by rw [Real.norm_eq_abs,abs_of_nonneg (show 0≤tail t from measureReal_nonneg)]; exact ht')
  rw [hi.integral_eq_integral_meas_le hn]
  change (∫ t,tail t ∂V) ≤ _
  have hG : (∫ t,g t ∂V) = Real.exp (1/2)*D := by
    unfold g
    rw [integral_const_mul,integral_exp_mul_Ioi hdec 0]
    simp
  exact (integral_mono_ae htail hmg hdom).trans_eq hG

open LPP.Shape

/-- Exact integrated cost form of the lower-tail bound used in §13.1:
Given one good endpoint probability, bound its negative first moment
by C(u/r+A/r²), with no extra shape or scale hypothesis. -/
theorem conditionB_endpointNegMean_from_good {n : ℕ} (y : Fin (n+1))
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : LPP.ConditionB μ)
    (d u r : ℝ) (hu : 0 ≤ u) (hr : 0 < r)
    (hgood : r ≤ (Measure.infinitePi (fun _ : Site n => (μ : Measure ℝᵒᵈ))).real
      (highEndpoint y (LPP.Landscape.intercept (simplex μ) d) d u)) :
    let b := LPP.Landscape.intercept (simplex μ) d
    let A := timeScale n (μ : Measure ℝᵒᵈ) b d
    endpointNegMean n y (μ : Measure ℝᵒᵈ) b d ≤
      Real.exp (1/2)* (4*(23+|b|+|d|)*(u/r+A/r^2)) := by
  letI hdual : IsProbabilityMeasure (μ : Measure ℝᵒᵈ) := inferInstanceAs (IsProbabilityMeasure μ)
  dsimp only
  let b := LPP.Landscape.intercept (simplex μ) d
  let A := timeScale n (μ : Measure ℝᵒᵈ) b d
  let D := 4*(23+|b|+|d|)*(u/r+A/r^2)
  let M : Measure (Site n → ℝᵒᵈ) := Measure.infinitePi (fun _ : Site n => (μ : Measure ℝᵒᵈ))
  let X := fun x : Site n → ℝᵒᵈ => max 0 (-endpointScore y x b d)
  have hμ' : ∀ᵐ w ∂(μ : Measure ℝᵒᵈ), 0 ≤ OrderDual.ofDual w ∧ OrderDual.ofDual w ≤ 1 := by
    change ∀ᵐ w ∂μ, w ∈ Icc (0:ℝ) 1
    rw [← hμ.support]
    exact Measure.support_mem_ae
  have hi : Integrable X M := @endpoint_neg_integrable n y (μ : Measure ℝᵒᵈ) hdual hμ' b d
  have hA : 0 < A := (by norm_num : (0:ℝ)<1).trans_le (timeScale_ge_one n _ b d)
  have hD : 0 < D := by unfold D; positivity
  have ht (t : ℝ) (ht' : 0 < t) : M.real {x | t ≤ X x} ≤ Real.exp (1/2-t/D) := by
    have he : {x | t ≤ X x} = {x | endpointScore y x b d ≤ -t} := by
      ext x
      change t ≤ max 0 (-endpointScore y x b d) ↔ endpointScore y x b d ≤ -t
      rw [le_max_iff]
      constructor
      · rintro (h | h)
        · linarith
        · linarith
      · intro h
        exact Or.inr (by linarith)
    rw [he]
    exact conditionB_slope_lower_tail y μ hμ d u r t hu hr ht'.le hgood
  letI hM : IsProbabilityMeasure M := by exact inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi (fun _ : Site n => μ)))
  exact expectation_from_exponential_tail M X hi (Filter.Eventually.of_forall fun _ => le_max_left ..) D hD ht

#print axioms expectation_from_exponential_tail
#print axioms conditionB_endpointNegMean_from_good
end KpzJumpAudit.FiniteLPP
