import JumpTubeSecondMoment
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace KpzJumpAudit

theorem abs_integral_mul_le_sqrt_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    |∫ ω,X ω*Y ω ∂P|≤Real.sqrt (∫ ω,(X ω)^2 ∂P)*Real.sqrt (∫ ω,(Y ω)^2 ∂P) := by
  have hx : MemLp (fun ω => |X ω|) (ENNReal.ofReal 2) P := by simpa using hX.norm
  have hy : MemLp (fun ω => |Y ω|) (ENNReal.ofReal 2) P := by simpa using hY.norm
  have hc := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (ae_of_all _ fun _ => abs_nonneg _) (ae_of_all _ fun _ => abs_nonneg _) hx hy
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  simpa only [Real.norm_eq_abs, abs_mul, Real.rpow_two, sq_abs, Real.sqrt_eq_rpow] using hc

/-- Actual product-environment second moment of a centered tube sum,
combined with Cauchy–Schwarz. -/
theorem tube_correlation_lower_bound {ι α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (g : α → ℝ) (hg : Measurable g)
    (hb : ∀ᵐ x ∂μ, |g x|≤1) (hm : ∫ x,g x ∂μ=0)
    (B : Finset ι) (F : (ι → α) → ℝ)
    (hF : MemLp F 2 (Measure.infinitePi fun _ : ι => μ)) (L : ℝ) (hL : 0≤L)
    (hcov : L≤∫ ω,F ω*(∑ v ∈ B,g (ω v)) ∂(Measure.infinitePi fun _ : ι => μ)) :
      L^2≤(∫ ω,(F ω)^2 ∂(Measure.infinitePi fun _ : ι => μ))*B.card := by
  let P := Measure.infinitePi fun _ : ι => μ
  let Y (ω : ι → α) := ∑ v ∈ B,g (ω v)
  obtain ⟨hY,hY2⟩ := tube_second_moment μ g hg hb hm B
  have hX0 : 0≤∫ ω,(F ω)^2 ∂P := integral_nonneg fun _ => sq_nonneg _
  have hY0 : 0≤∫ ω,(Y ω)^2 ∂P := integral_nonneg fun _ => sq_nonneg _
  have h := abs_integral_mul_le_sqrt_sq hF hY
  have h' : L≤Real.sqrt (∫ ω,(F ω)^2 ∂P)*Real.sqrt (∫ ω,(Y ω)^2 ∂P) :=
    hcov.trans ((le_abs_self _).trans h)
  have hsq := mul_le_mul h' h' hL (by positivity : 0≤Real.sqrt (∫ ω,(F ω)^2 ∂P)*Real.sqrt (∫ ω,(Y ω)^2 ∂P))
  rw [← sq,← sq,mul_pow,Real.sq_sqrt hX0,Real.sq_sqrt hY0] at hsq
  exact hsq.trans (mul_le_mul_of_nonneg_left hY2 hX0)

#print axioms tube_correlation_lower_bound
end KpzJumpAudit
