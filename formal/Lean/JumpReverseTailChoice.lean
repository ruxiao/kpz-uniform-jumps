import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Push
import Mathlib.Analysis.SpecialFunctions.Exp
noncomputable section
open Real Filter
open scoped Topology
namespace KpzJumpAudit.FiniteLPP

theorem reverse_small_error (c C M α : ℝ) (hc : 0<c) (hα : 0<α) :
    ∃ z : ℝ, 1≤z ∧
      4*(2*M*√(C*exp (-c*√z))+z*(C*exp (-c*√z)))<α/16 := by
  have hcT : Tendsto (fun t : ℝ => c*t) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hc).2 tendsto_id
  have he : Tendsto (fun t : ℝ => C*exp (-c*t)) atTop (𝓝 0) := by
    have H := (tendsto_exp_neg_atTop_nhds_zero.comp hcT).const_mul C
    simpa [Function.comp_def] using H
  have hpoly : Tendsto (fun t : ℝ => t^2*(C*exp (-c*t))) atTop (𝓝 0) := by
    have H := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp hcT).const_mul (C/c^2)
    simp only [Function.comp_def, mul_zero] at H
    apply H.congr
    intro x
    field_simp
    <;> ring
  have hs : Tendsto (fun t : ℝ => √(C*exp (-c*t))) atTop (𝓝 0) := by simpa using he.sqrt
  have H : Tendsto (fun t : ℝ => 4*(2*M*√(C*exp (-c*t))+t^2*(C*exp (-c*t)))) atTop (𝓝 0) := by
    simpa only [mul_zero,zero_add] using ((hs.const_mul (2*M)).add hpoly).const_mul 4
  have hev : ∀ᶠ t in atTop, 4*(2*M*√(C*exp (-c*t))+t^2*(C*exp (-c*t)))<α/16 :=
    H.eventually (gt_mem_nhds (by positivity : 0<α/16))
  obtain ⟨t,ht,hsmall⟩ := ((eventually_ge_atTop (1:ℝ)).and hev).exists
  refine ⟨t^2,by nlinarith only [ht, mul_nonneg (show 0≤t-1 by linarith) (show 0≤t+1 by linarith)],?_⟩
  rw [Real.sqrt_sq (by linarith)]
  exact hsmall

#print axioms reverse_small_error
end KpzJumpAudit.FiniteLPP
