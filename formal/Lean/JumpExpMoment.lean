import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

noncomputable section
open MeasureTheory Set

namespace KpzJumpAudit

/-- Integrating the exponential tail at half its rate, uniformly over
the underlying probability space. No integrability of the tail is assumed. -/
theorem half_rate_moment (r B : ℝ) (hr : 0 < r) (hB : 0 ≤ B) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {Ω : Type} [MeasurableSpace Ω]
      (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℝ)
      (hi : Integrable (fun x => Real.exp (r/2*X x)) μ)
      (ht : ∀ z ≥ 1, μ.real {x | z < X x} ≤ B*Real.exp (-r*z)),
      (∫ x, Real.exp (r/2*X x) ∂μ) ≤ C := by
  let D := (1+Real.exp (r/2))^2+4*B
  let V := (volume : Measure ℝ).restrict (Ioi 0)
  let g (t : ℝ) := D*(t+1)^(-2:ℝ)
  have hD : 0 ≤ D := by unfold D; positivity
  have hg : Integrable g V :=
    (integrableOn_add_rpow_Ioi_of_lt (a := (-2:ℝ)) (c := 0) (m := 1)
      (by norm_num) (by norm_num)).const_mul D
  refine ⟨max 1 (∫ t,g t ∂V),le_max_left ..,?_⟩
  intro Ω _ μ _ X hi ht
  let Y (x : Ω) := Real.exp (r/2*X x)
  let tail (t : ℝ) := μ.real {x | t < Y x}
  have hY : 0 ≤ᵐ[μ] Y := Filter.Eventually.of_forall fun x => (Real.exp_pos _).le
  have hm : Measurable tail := Antitone.measurable fun s t hst =>
    measureReal_mono (fun x hx => hst.trans_lt hx)
  have hdom : ∀ᵐ t ∂V, tail t ≤ g t := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht0
    have ht0' : 0 < t := ht0
    have htp : 0 < t+1 := by linarith
    have hg' : g t = D/(t+1)^2 := by
      unfold g
      rw [Real.rpow_neg htp.le, Real.rpow_two,div_eq_mul_inv]
    rw [hg']
    by_cases h : t < Real.exp (r/2)
    · apply (measureReal_le_one (μ := μ)).trans
      apply (le_div_iff₀ (by positivity : 0 < (t+1)^2)).mpr
      unfold D
      have hp := sq_le_sq' (show -(1+Real.exp (r/2)) ≤ t+1 by linarith [Real.exp_pos (r/2)])
        (show t+1 ≤ 1+Real.exp (r/2) by linarith)
      nlinarith
    · have hlog : r/2 ≤ Real.log t := by
        rw [← Real.log_exp (r/2)]
        exact Real.strictMonoOn_log.monotoneOn (Real.exp_pos _) ht0' (le_of_not_gt h)
      have hz : 1 ≤ Real.log t/(r/2) := (le_div_iff₀ (by positivity : 0 < r/2)).mpr (by linarith)
      have he : {x | t < Y x} = {x | Real.log t/(r/2) < X x} := by
        ext x
        change t < Real.exp (r/2*X x) ↔ Real.log t/(r/2) < X x
        calc
          _ ↔ Real.exp (Real.log t) < Real.exp (r/2*X x) := by rw [Real.exp_log ht0']
          _ ↔ _ := by rw [Real.exp_lt_exp,div_lt_iff₀ (by positivity : 0 < r/2),mul_comm (X x)]
      have hb := ht (Real.log t/(r/2)) hz
      have hexp : Real.exp (-r*(Real.log t/(r/2))) = 1/t^2 := by
        have e : -r*(Real.log t/(r/2)) = -(2*Real.log t) := by field_simp
        rw [e,Real.exp_neg,two_mul,Real.exp_add,Real.exp_log ht0']
        ring
      change μ.real {x | t < Y x} ≤ D/(t+1)^2
      rw [he]
      rw [hexp] at hb
      apply hb.trans
      have ht1 : 1 ≤ t := (Real.one_le_exp (by positivity : 0 ≤ r/2)).trans (le_of_not_gt h)
      have hs : (t+1)^2 ≤ 4*t^2 := by nlinarith [mul_nonneg (show 0≤t-1 by linarith) (show 0≤3*t+1 by positivity)]
      have hsq : 0 < t^2 := by positivity
      rw [mul_one_div]
      apply (div_le_div_iff₀ hsq (by positivity : 0 < (t+1)^2)).mpr
      have h1 := mul_le_mul_of_nonneg_left hs hB
      have h2 : 4*B ≤ D := by unfold D; nlinarith [sq_nonneg (1+Real.exp (r/2))]
      exact h1.trans (by nlinarith [mul_le_mul_of_nonneg_right h2 hsq.le])
  have hiTail : Integrable tail V := hg.mono' hm.aestronglyMeasurable
    (hdom.mono fun t ht => by rw [Real.norm_eq_abs,abs_of_nonneg (show 0≤tail t from measureReal_nonneg)]; exact ht)
  change (∫ x,Y x ∂μ) ≤ _
  rw [hi.integral_eq_integral_meas_lt hY]
  exact (integral_mono_ae hiTail hg hdom).trans (le_max_right ..)

#print axioms half_rate_moment
end KpzJumpAudit
