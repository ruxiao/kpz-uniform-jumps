import JumpFreeTubeBound
import JumpSharedStrip

noncomputable section
open MeasureTheory Set LPP.Shape
namespace KpzJumpAudit.FiniteLPP

/-- The finite padded estimate implies an actual unpadded free path bound.
The auxiliary square and origin can be chosen separately for every T. -/
theorem conditionB_freePathExcess_shared (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : LPP.ConditionB μ) (d : ℝ) (r : ℕ) (hshared : SharedStripBound μ d r) :
      let b := LPP.Landscape.intercept (simplex μ) d
      let K := (r:ℝ)^4
      let κ := (r:ℝ)^5/(16*(8*(r:ℝ)^2+1))
      let rate := Real.log 100/(3*(r:ℝ)^5)
      0<κ ∧ 0<rate ∧
      ∀ T : ℕ, 0<T → ∀ z : ℝ, 1≤z →
        (Measure.infinitePi (fun _ : Site T => (μ : Measure ℝᵒᵈ))).real
          (freePathExcess T (μ : Measure ℝᵒᵈ) b d K κ z)≤300*Real.exp (-rate*z) := by
  letI hdual : IsProbabilityMeasure (μ : Measure ℝᵒᵈ) := inferInstanceAs (IsProbabilityMeasure μ)
  obtain ⟨hr,hκ,hrate,hstrip,hterm⟩ := hshared
  let b := LPP.Landscape.intercept (simplex μ) d
  let K := (r:ℝ)^4
  let κ := (r:ℝ)^5/(16*(8*(r:ℝ)^2+1))
  let rate := Real.log 100/(3*(r:ℝ)^5)
  refine ⟨hκ,hrate,?_⟩
  intro T hT z hz
  let W := timeWidth T (μ : Measure ℝᵒᵈ) b d K
  obtain ⟨x,hx⟩ := exists_nat_ge (8*(r:ℝ)^2*W+2*W+2*T)
  obtain ⟨N,hN⟩ := exists_nat_ge ((x:ℝ)+3*T+16*(r:ℝ)^2*W+W)
  have htx : x+T ≤ N := by
    have H : (x:ℝ)+T≤N := by
      have hnn : 0≤16*(r:ℝ)^2*W+(W:ℝ) := by positivity
      linarith only [hN,hnn,show (0:ℝ)≤T by positivity]
    exact_mod_cast H
  have ht : T≤N := by omega
  refine (@freePathExcess_le_padded T N x (μ : Measure ℝᵒᵈ) hdual b d K κ z ht htx).trans
    (hstrip N T hT x z hz hx ?_)
  change (x:ℝ)+W≤(N:ℝ)-3*T-16*(r:ℝ)^2*W
  linarith only [hN]

#print axioms conditionB_freePathExcess_shared
end KpzJumpAudit.FiniteLPP
