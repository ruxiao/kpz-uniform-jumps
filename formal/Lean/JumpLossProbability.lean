import JumpTubeVariance
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp

noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace KpzJumpAudit

/-- A nonnegative score loss of mean at least 1/2 and second moment
at most M loses at least 1/4 with probability at least 1/(16M).
This is the quantitative record-loss step. -/
theorem record_loss_probability {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : Ω → ℝ) (hX : Measurable X)
    (hLp : MemLp X 2 P) (hmean : (1/2:ℝ)≤∫ ω,X ω ∂P)
    (M : ℝ) (hM : 0<M) (hsecond : (∫ ω,(X ω)^2 ∂P)≤M) :
    1/(16*M)≤P.real {ω | (1/4:ℝ)<X ω} := by
  let E : Set Ω := {ω | (1/4:ℝ)<X ω}
  let Y : Ω → ℝ := E.indicator fun _ => 1
  have hE : MeasurableSet E := measurableSet_lt measurable_const hX
  have hYm : Measurable Y := measurable_const.indicator hE
  have hY : MemLp Y 2 P := MemLp.of_bound hYm.aestronglyMeasurable 1
    (ae_of_all _ fun ω => by by_cases h : ω∈E <;> simp [Y,h])
  have hXY : Integrable (fun ω=>X ω*Y ω) P := hLp.integrable_mul hY
  have hXi : Integrable X P := hLp.integrable one_le_two
  have hbound : ∀ ω,X ω≤1/4+X ω*Y ω := by
    intro ω
    by_cases h : ω∈E
    · simp only [Y,indicator_of_mem h,mul_one];linarith
    · have H : X ω≤1/4 := le_of_not_gt h
      simpa [Y,h] using H
  have hi := integral_mono hXi ((integrable_const (1/4:ℝ)).add hXY) hbound
  rw [integral_add' (integrable_const _) hXY,integral_const] at hi
  simp only [probReal_univ,one_smul] at hi
  have hc : (1/4:ℝ)≤∫ ω,X ω*Y ω ∂P := by linarith only [hi,hmean]
  have he : (∫ ω,(Y ω)^2 ∂P)=P.real E := by
    have hf : (fun ω => (Y ω)^2)=E.indicator (fun _ => (1:ℝ)) := by
      funext ω
      by_cases h : ω∈E <;> simp [Y,h]
    rw [hf,integral_indicator hE,setIntegral_const,smul_eq_mul,mul_one]
  have hcs := abs_integral_mul_le_sqrt_sq hLp hY
  have hcs' := hc.trans ((le_abs_self _).trans hcs)
  have hnonneg : 0≤∫ ω,(X ω)^2 ∂P := integral_nonneg fun _ => sq_nonneg _
  have hnonnegY : 0≤∫ ω,(Y ω)^2 ∂P := integral_nonneg fun _ => sq_nonneg _
  have hs := mul_le_mul hcs' hcs' (by norm_num : (0:ℝ)≤1/4) (by positivity)
  rw [←sq,←sq,mul_pow,Real.sq_sqrt hnonneg,Real.sq_sqrt hnonnegY,he] at hs
  have H := hs.trans (mul_le_mul_of_nonneg_right hsecond (measureReal_nonneg (μ := P)))
  apply (div_le_iff₀ (by positivity : 0<16*M)).mpr
  change 1≤P.real E*(16*M)
  nlinarith only [H]

#print axioms record_loss_probability
end KpzJumpAudit
