module

public import LPP.Profile.MomentRaw

/-! # Integral form of the finite-block moment bounds, p. 52 -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped ENNReal

namespace LPP.Profile
open Stationary

theorem integral_rpow_of_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {r A : ℝ} (hr : 1 ≤ r) (hA : 0 ≤ A) (hX : ∀ ω, 0 ≤ X ω)
    (hb : eLpNorm X (ENNReal.ofReal r) P ≤ ENNReal.ofReal A) :
    Integrable (fun ω => X ω ^ r) P ∧ (∫ ω, X ω ^ r ∂P) ≤ A ^ r := by
  have hr' := zero_lt_one.trans_le hr
  have h0 := (ENNReal.ofReal_pos.mpr hr').ne'
  have hm : MemLp X (ENNReal.ofReal r) P := lt_of_le_of_lt hb ENNReal.ofReal_lt_top
  have hi := hm.integrable_norm_rpow h0 ENNReal.ofReal_ne_top
  rw [hm.eLpNorm_eq_integral_rpow_norm h0 ENNReal.ofReal_ne_top,
    ENNReal.ofReal_le_ofReal_iff hA] at hb
  simp only [Real.norm_eq_abs, abs_of_nonneg (hX _), ENNReal.toReal_ofReal hr'.le] at hi hb
  have hn : 0 ≤ ∫ ω, X ω ^ r ∂P := integral_nonneg fun ω => Real.rpow_nonneg (hX ω) _
  have h := Real.rpow_le_rpow (Real.rpow_nonneg hn _) hb hr'.le
  rw [← Real.rpow_mul hn, inv_mul_cancel₀ hr'.ne', Real.rpow_one] at h
  exact ⟨hi, h⟩

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {ν : ProbabilityMeasure State}
  {p C r : ℝ} {k : ℕ} {S : Finset ℤ}
variable (hmax : MaxBound μ p ν C) (hC : 0 ≤ C)
include hmax hC

theorem integral_rpow_blockMax (t j : ℤ) (hS : ∀ i ∈ S, |i - j| ≤ (k : ℤ)) (hr : 1 ≤ r) :
    Integrable (fun s => blockMax (Shape.slope μ p) j S (pinned t s) ^ r) (ν : Measure State) ∧
    (∫ s, blockMax (Shape.slope μ p) j S (pinned t s) ^ r ∂(ν : Measure State)) ≤
      (C * r * Real.sqrt k) ^ r := by
  have hr' := zero_lt_one.trans_le hr
  exact integral_rpow_of_bound hr (by positivity) (fun _ => blockMax_nonneg ..)
    (eLpNorm_blockMax hmax t j hS hr)

theorem integral_rpow_rowMax (t : ℤ) (hS : ∀ i ∈ S, |i| ≤ (k : ℤ)) (hr : 1 ≤ r) :
    Integrable (fun s => rowMax S (pinned t s) ^ r) (ν : Measure State) ∧
    (∫ s, rowMax S (pinned t s) ^ r ∂(ν : Measure State)) ≤
      (C * r * Real.sqrt k + |Shape.slope μ p| * k) ^ r := by
  have hr' := zero_lt_one.trans_le hr
  have h := eLpNorm_rowMax hmax t hS hr
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)] at h
  exact integral_rpow_of_bound hr (by positivity) (fun _ => rowMax_nonneg ..) h

end LPP.Profile
