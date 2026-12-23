import JumpActualSeparationIdentity
import JumpSurvivalDecay
import JumpUniformSharedScaleBundle
import JumpActualTiltFamily

set_option maxHeartbeats 1600000
noncomputable section
open Classical MeasureTheory Set Filter Topology LPP.Shape LPP.Landscape LPP.Directional LPP.Stationary LPP.Profile
namespace KpzJumpAudit.FiniteLPP

/-- Exact separation identity for actual fixed iid Uniform weights,
at any two finite ordered slopes. The ancestor remainder is removed
by the proved Uniform scale and variance/width bounds, not assumed. -/
theorem uniform_separation_identity (d e : ℝ) (hde : d≤e)
    (B C : BusemannField)
    (hB : BusemannLimit LPP.uniformWeights (uniformContact d) B)
    (hC : BusemannLimit LPP.uniformWeights (uniformContact e) C) :
    let μ := LPP.uniformWeights
    let f := fun k=>(LPP.iid μ).real (actualBirthSurvival B C k)
    Summable f ∧
      (LPP.iid μ).real {s | actualPairDifference B C s 0 (-1)<actualPairDifference B C s 0 0}=∑' k,f k := by
  let μ := LPP.uniformWeights
  obtain ⟨r,hr,hstrip,⟨C₁,C₂,C₃,hC₁,hC₂,hC₃,Hscale⟩,_,_,⟨K,γ,Cw,Bm,hK,hγ,hCw,hBm,Hfields⟩,_⟩ :=
    uniform_shared_scale_bundle d e hde
  obtain ⟨ν,B',hν,hlimB,hrepB,hB',hmB,hRate,_⟩ := Hfields d ⟨le_rfl,hde⟩
  obtain ⟨ξ,C',hξ,hlimC,hrepC,hC',hmC,_,_⟩ := Hfields e ⟨hde,le_rfl⟩
  let b := intercept (simplex μ) d
  let W := fun n=>(timeWidth n (μ:Measure ℝᵒᵈ) b d ((r:ℝ)^4):ℝ)
  let R := iidSurvivalRate μ (centeredProfileLaw ν d) b d
  have hR : Tendsto R atTop (𝓝 0) := by
    apply survival_decay W R (C₁*C₂) K (mul_pos hC₁ hC₂) hK
    intro n hn
    have hK' : (1:ℝ)≤(r:ℝ)^4 := one_le_pow₀ (by exact_mod_cast (show 1≤r by omega))
    letI hdual : IsProbabilityMeasure (μ:Measure ℝᵒᵈ) := inferInstanceAs (IsProbabilityMeasure LPP.uniformWeights)
    have hw : 0<W n := by
      unfold W
      exact_mod_cast (@timeWidth_pos n (μ:Measure ℝᵒᵈ) hdual uniform_unit_ae b d ((r:ℝ)^4) hK')
    have H := Hscale d (show d∈Icc d e from ⟨le_rfl,hde⟩) n hn
    dsimp only at H
    let A := timeScale n (μ:Measure ℝᵒᵈ) b d
    change (n:ℝ)≤C₁*W n*A^2 ∧ A^2≤C₂*W n ∧ W n≤C₃*A^2 at H
    have H' := mul_le_mul_of_nonneg_left H.2.1 (mul_nonneg hC₁.le hw.le)
    have hr' := hRate n hn
    change W n*(ν:Measure State).real {s | stationaryAncestor s n 0≠stationaryAncestor s n 1}≤K at hr'
    rw [stationary_survival_rate hν (uniform_contact_interior d) hlimB b d n] at hr'
    exact ⟨hw,measureReal_nonneg,H.1.trans (by nlinarith only [H']),hr'⟩
  have H := actual_separation_identity LPP.uniform_conditionB (uniform_contact_interior d)
    (uniform_contact_interior e) (uniform_contact_antitone hde) hB' hC' hν hξ hrepB hrepC hlimB hlimC b d hR
  have HB := hB.unique hB' (uniform_contact_interior d)
  have HC := hC.unique hC' (uniform_contact_interior e)
  have hf : (fun k=>(LPP.iid μ).real (actualBirthSurvival B C k))=
      (fun k=>(LPP.iid μ).real (actualBirthSurvival B' C' k)) := by
    funext k
    apply measureReal_congr
    filter_upwards [HB,HC] with ω hω hω'
    have h1 : actualTiltState B ω=actualTiltState B' ω := by funext x;change (B ω x 0,ω x)=(B' ω x 0,ω x);rw [hω]
    have h2 : actualTiltState C ω=actualTiltState C' ω := by funext x;change (C ω x 0,ω x)=(C' ω x 0,ω x);rw [hω']
    simp only [actualBirthSurvival,mem_setOf_eq,actualPairLabel,h1,h2]
  have hD : {s | actualPairDifference B C s 0 (-1)<actualPairDifference B C s 0 0}=ᵐ[LPP.iid μ]
      {s | actualPairDifference B' C' s 0 (-1)<actualPairDifference B' C' s 0 0} := by
    filter_upwards [HB,HC] with ω hω hω'
    have h1 : actualTiltState B ω=actualTiltState B' ω := by funext x;change (B ω x 0,ω x)=(B' ω x 0,ω x);rw [hω]
    have h2 : actualTiltState C ω=actualTiltState C' ω := by funext x;change (C ω x 0,ω x)=(C' ω x 0,ω x);rw [hω']
    simp only [actualPairDifference,h1,h2]
  dsimp only at H ⊢
  rw [hf,measureReal_congr hD]
  exact H

#print axioms uniform_separation_identity
end KpzJumpAudit.FiniteLPP
