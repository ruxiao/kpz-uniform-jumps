import JumpSharedStrip
import JumpCompactWidthUpper
import JumpCompactAttachment
import JumpCompactInputConstants

noncomputable section
open MeasureTheory Set LPP.Shape LPP.Landscape
namespace KpzJumpAudit.FiniteLPP

theorem uniform_timeWidth_upper_compact (a e : ℝ) (hae : a≤e) (r : ℕ) (hr : 10≤r)
    (H : ∀ d∈Icc a e,SharedStripBound LPP.uniformWeights d r) :
    ∃ C : ℝ,0<C ∧ ∀ v∈Ioo (0:ℝ) 1,deriv (simplex LPP.uniformWeights) v∈Icc a e → ∀ T : ℕ,0<T →
      let d := deriv (simplex LPP.uniformWeights) v
      let b := intercept (simplex LPP.uniformWeights) d
      let K := (r:ℝ)^4
      let A := timeScale T (LPP.uniformWeights:Measure ℝᵒᵈ) b d
      let W := timeWidth T (LPP.uniformWeights:Measure ℝᵒᵈ) b d K
      (W:ℝ)≤C*A^2 := by
  let μ := LPP.uniformWeights
  let hμ := LPP.uniform_conditionB
  let κ := (r:ℝ)^5/(16*(8*(r:ℝ)^2+1))
  let rate := Real.log 100/(3*(r:ℝ)^5)
  have hr0 : (0:ℝ)<r := by exact_mod_cast (show 0<r by omega)
  have hκ : 0<κ := by unfold κ;positivity
  have hrate : 0<rate := by unfold rate;positivity
  obtain ⟨C,hC,HC⟩ := endpoint_attachment_mean_uniform μ hμ (Icc a e) r κ rate hκ hrate
    (fun d hd=>(H d hd).2.2.2.1)
  obtain ⟨hp₀,hp₁,hlabels⟩ := compact_slope_label_bounds μ hμ a e hae
  have hinv (v : ℝ) (hv : v∈Ioo (0:ℝ) 1)
      (hp : label μ (deriv (simplex μ) v)∈Icc (label μ a) (label μ e)) :
      deriv (simplex μ) v∈Icc a e :=
    ⟨((strictMono_label hμ).le_iff_le).mp hp.1,((strictMono_label hμ).le_iff_le).mp hp.2⟩
  obtain ⟨M,hM,HM⟩ := uniform_timeWidth_upper_from_attachment_compact (label μ a) (label μ e) hp₀ hp₁ r C hC
    (fun v hv hp=>HC (deriv (simplex μ) v) (hinv v hv hp))
  exact ⟨M,hM,fun v hv hd=>HM v hv (hlabels _ hd)⟩

#print axioms uniform_timeWidth_upper_compact
end KpzJumpAudit.FiniteLPP
