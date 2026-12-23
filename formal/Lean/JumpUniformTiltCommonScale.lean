import JumpActualTiltCommonBarrier
import JumpUniformSharedScaleBundle

noncomputable section
open Classical MeasureTheory Set Real LPP LPP.Shape LPP.Landscape LPP.Stationary
namespace KpzJumpAudit.FiniteLPP

/-- The fluctuation scale W~A² implies the same endpoint barrier
constants can be chosen on a compact set before selecting a tilt
mesh. This step does not assume an n^(2/3) width exponent. -/
theorem uniform_scale_barrier_ratio (C₂ C₃ A : ℝ) (W : ℕ)
    (hA : 1≤A) (hC₂ : 0<C₂) (hC₃ : 0<C₃)
    (hlo : A^2≤C₂*W) (hhi : (W:ℝ)≤C₃*A^2) :
    0<W ∧ Real.sqrt (W:ℝ)≤Real.sqrt C₃*A ∧ A/W≤C₂/A ∧ A/W≤C₂ := by
  have hA' : 0<A := zero_lt_one.trans_le hA
  have hW' : 0<(W:ℝ) := pos_of_mul_pos_right ((sq_pos_of_pos hA').trans_le hlo) hC₂.le
  have hratio : A/W≤C₂/A := by
    apply (div_le_div_iff₀ hW' hA').2
    simpa [pow_two,mul_comm] using hlo
  refine ⟨by exact_mod_cast hW',?_,hratio,hratio.trans ?_⟩
  · calc
      _≤Real.sqrt (C₃*A^2) := Real.sqrt_le_sqrt hhi
      _=Real.sqrt C₃*A := by rw [Real.sqrt_mul hC₃.le,Real.sqrt_sq hA'.le] <;> positivity
  · exact (div_le_iff₀ hA').2 (by nlinarith only [mul_le_mul_of_nonneg_left hA hC₂.le])

#print axioms uniform_scale_barrier_ratio
end KpzJumpAudit.FiniteLPP
