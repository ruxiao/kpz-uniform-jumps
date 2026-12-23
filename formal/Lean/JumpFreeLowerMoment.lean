import JumpTailMean
import JumpWidth

noncomputable section
open MeasureTheory Set LPP.Shape
namespace KpzJumpAudit.FiniteLPP

/-- The preferred endpoint produces a lower exponential tail for the
actual free score. This removes the probability premise on a
preassigned endpoint in §12.2. -/
theorem freeScore_negative_normalized_tail (n : ℕ) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : LPP.ConditionB μ) (d z : ℝ) (hz : 0≤z) :
    let b := LPP.Landscape.intercept (simplex μ) d
    let A := timeScale n (μ : Measure ℝᵒᵈ) b d
    (Measure.infinitePi (fun _ : Site n => (μ : Measure ℝᵒᵈ))).real
      {ω | freeScore n ω b d ≤ -z*A} ≤
        Real.exp (1/2-z/(32*(23+|b|+|d|))) := by
  letI hdual : IsProbabilityMeasure (μ : Measure ℝᵒᵈ) := inferInstanceAs (IsProbabilityMeasure μ)
  dsimp only
  let b := LPP.Landscape.intercept (simplex μ) d
  let A := timeScale n (μ : Measure ℝᵒᵈ) b d
  let M := Measure.infinitePi (fun _ : Site n => (μ : Measure ℝᵒᵈ))
  let y := preferredY n (μ : Measure ℝᵒᵈ) b d
  have hA : 0 < A := (by norm_num : (0:ℝ)<1).trans_le (timeScale_ge_one n _ b d)
  have hμ' : ∀ᵐ w ∂(μ : Measure ℝᵒᵈ),0≤OrderDual.ofDual w ∧ OrderDual.ofDual w≤1 := by
    change ∀ᵐ w ∂μ,w∈Icc (0:ℝ) 1
    rw [←hμ.support]
    exact Measure.support_mem_ae
  have hmean : endpointNegMean n y (μ : Measure ℝᵒᵈ) b d ≤ A := by
    change endpointNegMean n (preferredY n (μ : Measure ℝᵒᵈ) b d) (μ : Measure ℝᵒᵈ) b d ≤ A
    rw [preferredY_spec n (μ : Measure ℝᵒᵈ) b d]
    linarith only [preferred_le_timeScale_sub n n le_rfl (μ : Measure ℝᵒᵈ) b d]
  have hg := @preferred_half_of_mean n y (μ : Measure ℝᵒᵈ) hdual hμ' b d A hA hmean
  have hgood : (1/2:ℝ)≤M.real (highEndpoint y b d (2*A)) := by
    exact hg
  have h := conditionB_slope_lower_tail y μ hμ d (2*A) (1/2) (z*A) (by positivity) (by norm_num) (by positivity) hgood
  change M.real {ω | endpointScore y ω b d ≤ -(z*A)} ≤
    Real.exp (1/2-(z*A)/(4*(23+|b|+|d|)*(2*A/(1/2)+A/(1/2)^2))) at h
  have he : (z*A)/(4*(23+|b|+|d|)*(2*A/(1/2)+A/(1/2)^2))=
    z/(32*(23+|b|+|d|)) := by
    have hb : 23+|b|+|d| ≠ 0 := by positivity
    field_simp
    <;> ring
  rw [he] at h
  apply (measureReal_mono (μ := M) ?_).trans h
  intro ω hω
  change endpointScore y ω b d ≤ -(z*A)
  change freeScore n ω b d ≤ -z*A at hω
  exact (freeScore_ge_endpoint y ω b d).trans (by simpa only [neg_mul] using hω)

#print axioms freeScore_negative_normalized_tail
end KpzJumpAudit.FiniteLPP
