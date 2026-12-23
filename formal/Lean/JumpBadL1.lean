import JumpTubeVariance

noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace KpzJumpAudit

/-- Same identity as LPP.Profile.eLpNorm_two_eq_ofReal_sqrt_integral_sq,
proved directly to avoid importing the unrelated affine error chain. -/
theorem audit_eLpNorm_two_eq_ofReal_sqrt_integral_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} (hx : MemLp X 2 P) :
    eLpNorm X 2 P = ENNReal.ofReal (Real.sqrt (∫ ω, X ω ^ 2 ∂P)) := by
  rw [hx.eLpNorm_eq_integral_rpow_norm (by norm_num) ENNReal.ofNat_ne_top]
  simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_two, sq_abs,
    Real.sqrt_eq_rpow, one_div]

/-- L1 contribution of a bad event from a deterministic L2 norm bound. -/
theorem indicator_abs_L1 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ) (E : Set Ω) (hE : MeasurableSet E) (B : ℝ) (hB : 0≤B)
    (hX : eLpNorm X 2 P≤ENNReal.ofReal B) :
    (∫ s,E.indicator (fun s => |X s|) s ∂P)≤B*Real.sqrt (P.real E) := by
  have hLp : MemLp X 2 P := hX.trans_lt ENNReal.ofReal_lt_top
  let Y : Ω → ℝ := E.indicator fun _ => 1
  have hYm : Measurable Y := measurable_const.indicator hE
  have hY : MemLp Y 2 P := MemLp.of_bound hYm.aestronglyMeasurable 1
    (ae_of_all _ fun ω => by by_cases h : ω∈E <;> simp [Y,h])
  have h := abs_integral_mul_le_sqrt_sq hLp.norm hY
  have hEq : (fun s=>|X s| *Y s)=E.indicator (fun s=>|X s|) := by
    funext s
    by_cases hs : s∈E <;> simp [Y,hs]
  have hYsq : (∫ s,(Y s)^2 ∂P)=P.real E := by
    have hf : (fun s=>(Y s)^2)=E.indicator (fun _=>(1:ℝ)) := by
      funext s; by_cases hs : s∈E <;> simp [Y,hs]
    rw [hf,integral_indicator hE,setIntegral_const,smul_eq_mul,mul_one]
  have hXs : Real.sqrt (∫ s,(X s)^2 ∂P)≤B := by
    rw [audit_eLpNorm_two_eq_ofReal_sqrt_integral_sq hLp] at hX
    exact (ENNReal.ofReal_le_ofReal_iff hB).mp hX
  change |∫ s, |X s| *Y s ∂P|≤Real.sqrt (∫ s, |X s| ^2 ∂P)*Real.sqrt (∫ s,(Y s)^2 ∂P) at h
  rw [hEq,hYsq] at h
  simp only [sq_abs] at h
  exact (le_abs_self _).trans (h.trans (mul_le_mul_of_nonneg_right hXs (Real.sqrt_nonneg _)))

#print axioms indicator_abs_L1
end KpzJumpAudit
