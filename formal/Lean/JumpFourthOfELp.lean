import LPP.Directional.Proposition
import LPP.Model.Uniform
import Mathlib.MeasureTheory.Function.L2Space

noncomputable section
open Classical MeasureTheory Set Filter Topology ProbabilityTheory LPP LPP.Shape LPP.Stationary LPP.Directional LPP.Landscape LPP.LowerTail
open scoped ENNReal
namespace KpzJumpAudit

theorem fourth_of_eLp_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {A : ℝ} (hA : 0≤A)
    (hb : eLpNorm X (4:ℝ≥0∞) P ≤ ENNReal.ofReal A) :
    Integrable (fun ω => X ω ^4) P ∧ (∫ ω,X ω^4 ∂P) ≤ A^4 := by
  have hm : MemLp X (4:ℝ≥0∞) P := hb.trans_lt ENNReal.ofReal_lt_top
  have hi := hm.integrable_norm_rpow (by norm_num : (4:ℝ≥0∞) ≠ 0) (by norm_num : (4:ℝ≥0∞) ≠ ⊤)
  rw [hm.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num),ENNReal.ofReal_le_ofReal_iff hA] at hb
  norm_num [Real.norm_eq_abs,Real.rpow_natCast] at hi hb
  have he (x : ℝ) : |x|^4=x^4 := by
    rw [show 4=2*2 by norm_num,pow_mul,sq_abs,←pow_mul]
  simp_rw [he] at hi hb
  have hn : 0≤∫ ω,X ω ^4 ∂P := integral_nonneg (fun _ => by positivity)
  have h := Real.rpow_le_rpow (Real.rpow_nonneg hn _) hb (by norm_num : (0:ℝ)≤4)
  rw [← Real.rpow_mul hn] at h
  norm_num [Real.rpow_natCast] at h
  exact ⟨hi,h⟩


#print axioms fourth_of_eLp_bound
end KpzJumpAudit
