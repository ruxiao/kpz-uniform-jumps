import JumpCompactFullLoss
import JumpUniformCompactScales
import JumpActualSlopeRepresentation

noncomputable section
open MeasureTheory Set LPP.Shape LPP.Landscape
namespace KpzJumpAudit.FiniteLPP

/-- The actual scales and common full-duration loss on compact slopes,
with one simultaneous deterministic strip parameter r. No slope
selection after the constants are fixed. -/
theorem uniform_all_scales_loss_strip_compact (a e : ℝ) (hae : a≤e) :
    ∃ r : ℕ,10≤r ∧ (∀ d∈Icc a e,SharedStripBound LPP.uniformWeights d r) ∧ ∃ C₁ C₂ C₃ L U : ℝ,
      0<C₁ ∧ 0<C₂ ∧ 0<C₃ ∧ 0<L ∧ 0<U ∧
    (∀ d∈Icc a e,
      let μ := LPP.uniformWeights
      let b := intercept (simplex μ) d
      let K := (r:ℝ)^4
      ∀ T : ℕ,0<T →
        let A := timeScale T (μ:Measure ℝᵒᵈ) b d
        let W := (timeWidth T (μ:Measure ℝᵒᵈ) b d K:ℝ)
        (T:ℝ)≤C₁*W*A^2 ∧ A^2≤C₂*W ∧ W≤C₃*A^2 ∧
        L*T*deficitWidth μ d (A/T)≤W ∧ W≤U*T*deficitWidth μ d (A/T)) ∧
    ∀ B : ℝ,1≤B → ∃ T₀ : ℕ, ∃ p : ℝ,0<p ∧ ∀ d∈Icc a e,
      let μ := LPP.uniformWeights
      let b := intercept (simplex μ) d
      let K := (r:ℝ)^4
      ∀ T : ℕ,T₀≤T →
        let W := timeWidth T (μ:Measure ℝᵒᵈ) b d K
        let A := timeScale T (μ:Measure ℝᵒᵈ) b d
        ∃ M : ℕ,∀ N i : ℕ,M≤ i→i+W+M≤N →
          p≤(Measure.infinitePi (fun _ : Site N=>(μ:Measure ℝᵒᵈ))).real
            (segEvent N (middleWindowPred 0 T i W false) b d (-B*A))ᶜ := by
  -- Build a coefficient-bounded family directly rather than enlarge
  -- a fixed-slope existential parameter after the fact.
  let μ := LPP.uniformWeights
  let hμ := LPP.uniform_conditionB
  obtain ⟨D,B₁,hD,hB,HB⟩ := compact_slope_plane_bounds μ hμ a e
  obtain ⟨r,hs⟩ := sharedStripBound_bounded μ hμ D hD
  have hr : 10≤r := (hs a (HB a ⟨le_rfl,hae⟩).1).1
  have hS (d : ℝ) (hd : d∈Icc a e) : SharedStripBound μ d r := hs d (HB d hd).1
  obtain ⟨C₁,hC₁,H₁⟩ := uniform_time_le_width_scale_sq_bounded D hD r hr hs
  obtain ⟨C₂,hC₂,H₂⟩ := conditionB_scale_sq_le_width_bounded μ hμ D hD r hr hs
  obtain ⟨C₃,hC₃,H₃⟩ := uniform_timeWidth_upper_compact a e hae r hr hS
  obtain ⟨L,U,hL,hU,H₄⟩ := conditionB_shape_width_comparison_uniform μ hμ (Icc a e) r hr hS B₁ hB
    (fun d hd=> (HB d hd).2)
  have Hall : ∀ d∈Icc a e,
    let b := intercept (simplex μ) d
    let K := (r:ℝ)^4
    ∀ T : ℕ,0<T →
      let A := timeScale T (μ:Measure ℝᵒᵈ) b d
      let W := (timeWidth T (μ:Measure ℝᵒᵈ) b d K:ℝ)
      (T:ℝ)≤C₁*W*A^2 ∧ A^2≤C₂*W ∧ W≤C₃*A^2 ∧
      L*T*deficitWidth μ d (A/T)≤W ∧ W≤U*T*deficitWidth μ d (A/T) := by
    intro d hd
    obtain ⟨v,hv,he⟩ := actual_slope_represented μ hμ d
    dsimp only
    intro T hT
    have Hv := H₃ v hv (by rwa [he]) T hT
    dsimp only at Hv
    rw [he] at Hv
    exact ⟨H₁ d (HB d hd).1 T,H₂ d (HB d hd).1 T,Hv,(H₄ d hd T hT).1,(H₄ d hd T hT).2⟩
  obtain ⟨D',E,hD',hE,HR⟩ := uniform_scale_time_ratio_compact (Icc a e) r C₁ C₂ C₃ L U hC₁ hC₂ hC₃ hL hU Hall
  obtain ⟨T₁,α,hα,HP⟩ := uniform_P2_all_compact D hD r hr hs (Icc a e) (fun d hd=>(HB d hd).1)
    C₁ C₂ C₃ hC₁ hC₂ hC₃ (fun d hd T hT=>⟨(Hall d hd T hT).1,(Hall d hd T hT).2.1,(Hall d hd T hT).2.2.1⟩)
  exact ⟨r,hr,hS,C₁,C₂,C₃,L,U,hC₁,hC₂,hC₃,hL,hU,Hall,
    uniform_full_time_loss_compact (Icc a e) r hr hS D' E hD' hE HR T₁ α hα HP⟩

#print axioms uniform_all_scales_loss_strip_compact
end KpzJumpAudit.FiniteLPP
