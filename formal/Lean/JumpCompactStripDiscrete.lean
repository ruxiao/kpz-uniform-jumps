import JumpStartStrip
import JumpCompactCellParameters

noncomputable section
open MeasureTheory Set LPP.Shape
namespace KpzJumpAudit.FiniteLPP

/-- Real-measure start-window strip penalty, with constants chosen
uniformly in T from the actual ConditionB law and slope. A sufficiently
large finite square is simply a padded presentation of the local iid
array. This is the discrete exponential version of (13.1). -/
theorem conditionB_startStrip_discrete_bounded (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : LPP.ConditionB μ) (D : ℝ) (hD : 0≤D) :
    ∃ r : ℕ,10≤r ∧ ∀ d : ℝ, |LPP.Landscape.intercept (simplex μ) d|+|d|≤D →
      let b := LPP.Landscape.intercept (simplex μ) d
      let K := (r:ℝ)^4
      let η := (r:ℝ)^5
      ∀ N T : ℕ, 0<T → ∀ x0 : ℝ, ∀ L0 : ℕ, 0<L0 →
      (let W := timeWidth T (μ : Measure ℝᵒᵈ) b d K;8*(r:ℝ)^2*W+2*W+2*T≤x0) →
      (let W := timeWidth T (μ : Measure ℝᵒᵈ) b d K;x0+W≤(N:ℝ)-3*T-16*(r:ℝ)^2*W) →
        (Measure.infinitePi (fun _ : Site N => (μ : Measure ℝᵒᵈ))).real
          (startStripExcess N T (r^2) (μ : Measure ℝᵒᵈ) b d K η x0 L0)≤3*(1/100:ℝ)^L0 := by
  let hd : IsProbabilityMeasure (μ : Measure ℝᵒᵈ) := inferInstanceAs (IsProbabilityMeasure μ)
  obtain ⟨r,hr,H⟩ := conditionB_cell_parameters_bounded μ hμ D hD
  refine ⟨r,hr,?_⟩
  intro d hd'
  obtain ⟨hstep,hprob⟩ := H d hd'
  let b := LPP.Landscape.intercept (simplex μ) d
  let K := (r:ℝ)^4
  let η := (r:ℝ)^5
  have hμ' : ∀ᵐ w ∂(μ : Measure ℝᵒᵈ),0≤OrderDual.ofDual w ∧ OrderDual.ofDual w≤1 := by
    change ∀ᵐ w ∂μ,w∈Icc (0:ℝ) 1
    rw [← hμ.support];exact Measure.support_mem_ae
  have hK : 1≤K := by
    have h : (1:ℝ)≤r := by exact_mod_cast (show 1≤r by omega)
    exact one_le_pow₀ h
  have hq : 1≤r^2 := Nat.one_le_pow _ _ (by omega)
  dsimp only
  intro N T hT x0 L0 hL0 hlo hhi
  let W := timeWidth T (μ : Measure ℝᵒᵈ) b d K
  let A := timeScale T (μ : Measure ℝᵒᵈ) b d
  have hW : 1≤W := @timeWidth_pos T (μ : Measure ℝᵒᵈ) hd hμ' b d K hK
  have hA : 1≤A := timeScale_ge_one T _ b d
  have hη : 0<η := by unfold η;positivity
  have hH : 0<η*A := by positivity
  have hstep' : 1+|b|+|d|≤η*A := hstep.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hA hη.le)
  have hvel : 0≤(preferredPos T (μ : Measure ℝᵒᵈ) b d:ℝ)/T ∧
      (preferredPos T (μ : Measure ℝᵒᵈ) b d:ℝ)/T≤1 := by
    refine ⟨by positivity,?_⟩
    apply (div_le_iff₀ (by exact_mod_cast hT : (0:ℝ)<T)).mpr
    rw [one_mul]
    exact_mod_cast preferredPos_le T (μ : Measure ℝᵒᵈ) b d
  have hlo' : 8*((r^2:ℕ):ℝ)*W+2*W+2*T≤x0 := by push_cast;exact hlo
  have hhi' : x0+W≤(N:ℝ)-3*T-16*((r^2:ℕ):ℝ)*W := by push_cast;exact hhi
  exact @startStrip_bound N T (r^2) (μ : Measure ℝᵒᵈ) hd
    (Filter.Eventually.mono hμ' fun _ h => h.2) b d K η x0 L0 hL0 hq hW hlo' hhi' hH hstep' hvel (hprob N T hT)

#print axioms conditionB_startStrip_discrete_bounded
end KpzJumpAudit.FiniteLPP
