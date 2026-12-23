import JumpFirstRecordScale
import JumpWidth

noncomputable section
open MeasureTheory Set
namespace KpzJumpAudit.FiniteLPP

theorem record_width_smaller_scale (μ : Measure ℝᵒᵈ) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ w ∂μ,0≤OrderDual.ofDual w ∧ OrderDual.ofDual w≤1)
    (b d K a₀ ε : ℝ) (hK : 1≤K) (ha₀ : 0<a₀) (he : 0<ε) (he8 : 8*ε<1)
    (T t : ℕ) (ht : t≤T)
    (hrecord : timeScale t μ b d=timeScale T μ b d)
    (hsmall : timeScale 1 μ b d<ε*timeScale T μ b d)
    (hratio : ∀ h≤T, 0<h → (timeWidth h μ b d K:ℝ)/timeWidth T μ b d K ≥
      a₀*(timeScale h μ b d/timeScale T μ b d)^2) :
    ∃ u : ℕ,0<u ∧ 4*u<t ∧
      ε*timeScale T μ b d≤timeScale u μ b d ∧
      timeScale u μ b d≤2*ε*timeScale T μ b d ∧
      a₀*ε^2≤(timeWidth u μ b d K:ℝ)/timeWidth T μ b d K := by
  let a := fun n => timeScale n μ b d
  have hsub (m n : ℕ) : a (m+n)≤a m+a n := by
    exact (timeScale_subadditive μ hμ b d m n).trans (by linarith)
  have hA : 0<a t := (by norm_num : (0:ℝ)<1).trans_le (timeScale_ge_one t μ b d)
  obtain ⟨u,hu,hut,hlo,hhi⟩ := first_smaller_record_scale a (timeScale_mono μ b d)
    hsub t ε he he8 hA (by simpa only [a,hrecord] using hsmall)
  change ε*timeScale t μ b d≤timeScale u μ b d at hlo
  change timeScale u μ b d≤2*ε*timeScale t μ b d at hhi
  rw [hrecord] at hlo hhi
  have hA' : 0<timeScale T μ b d := (by norm_num : (0:ℝ)<1).trans_le (timeScale_ge_one T μ b d)
  have hr : ε≤timeScale u μ b d/timeScale T μ b d := (le_div_iff₀ hA').mpr hlo
  refine ⟨u,hu,hut,hlo,hhi,(mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he.le hr 2) ha₀.le).trans ?_⟩
  exact hratio u (by omega) hu

#print axioms record_width_smaller_scale
end KpzJumpAudit.FiniteLPP
