import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

noncomputable section
open MeasureTheory Filter Topology Set
namespace KpzJumpAudit

/-- Jensen at the true exponential moment, retaining the spatial penalty. -/
theorem mean_bound_from_moment {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℝ)
    (θ A C δ D : ℝ) (n : ℕ) (hθ : 0<θ) (hA : 0<A) (hC : 0<C)
    (hX : Integrable X μ) (hE : Integrable (fun x => Real.exp (θ*X x/A)) μ)
    (hbound : (∫ x,Real.exp (θ*X x/A) ∂μ) ≤ C^n*Real.exp (-δ*D)) :
    θ/A*(∫ x,X x ∂μ) ≤ (n:ℝ)*Real.log C-δ*D := by
  let Y (x : Ω) := (θ/A)*X x
  have hY : Integrable Y μ := hX.const_mul _
  have he (x : Ω) : Y x=θ*X x/A := by unfold Y;ring
  have hEY : Integrable (Real.exp ∘ Y) μ := by simpa only [Function.comp_def,he] using hE
  have hj := convexOn_exp.map_integral_le (μ := μ) Real.continuous_exp.continuousOn isClosed_univ
    (Filter.Eventually.of_forall fun _ => mem_univ _) hY hEY
  have hJ : Real.exp (θ/A*(∫ x,X x ∂μ)) ≤ C^n*Real.exp (-δ*D) := by
    unfold Y at hj
    rw [integral_const_mul] at hj
    exact hj.trans (by simpa only [Function.comp_def,he,Y] using hbound)
  have hlog : Real.log (Real.exp (θ/A*(∫ x,X x ∂μ))) ≤ Real.log (C^n*Real.exp (-δ*D)) :=
    Real.strictMonoOn_log.monotoneOn (Real.exp_pos _) (show 0 < C^n*Real.exp (-δ*D) by positivity) hJ
  rw [Real.log_exp,Real.log_mul (pow_ne_zero _ hC.ne') (Real.exp_ne_zero _),Real.log_pow,Real.log_exp] at hlog
  linarith

/-- Limit step of Eq.13.2, with the concrete constants retained.
The convergence premise is the expected-shape theorem for the specific
law; this statement alone does not prove it for any LPP model. -/
theorem shape_from_normalized_means (θ A C δ W T x c ψ : ℝ)
    (hθ : 0<θ) (hA : 0<A) (hC : 1≤C) (hδ : 0<δ) (hW : 0<W) (hT : 0<T)
    (hψ : 0≤ψ) (mean disp : ℕ → ℝ)
    (hm : Tendsto mean atTop (𝓝 (-T*ψ)))
    (hd : Tendsto disp atTop (𝓝 (|T*x-c|/W)))
    (hb : ∀ n, θ/A*mean n≤Real.log C-δ*disp n) :
    |T*x-c|≤W/δ*(Real.log C+θ*T*ψ/A) := by
  have h := le_of_tendsto_of_tendsto' (tendsto_const_nhds.mul hm)
    (tendsto_const_nhds.sub (tendsto_const_nhds.mul hd)) hb
  have e : θ/A*(-T*ψ)= -(θ*T*ψ/A) := by ring
  rw [e] at h
  have h' : δ*(|T*x-c|/W)≤Real.log C+θ*T*ψ/A := by linarith only [h]
  have h2 := (le_div_iff₀ hδ).mpr (show (|T*x-c|/W)*δ≤Real.log C+θ*T*ψ/A by nlinarith only [h'])
  have h3 := (div_le_iff₀ hW).mp h2
  calc
    _ ≤ (Real.log C+θ*T*ψ/A)/δ*W := h3
    _ = _ := by ring

#print axioms mean_bound_from_moment
#print axioms shape_from_normalized_means
end KpzJumpAudit
