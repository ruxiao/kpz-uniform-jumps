import JumpCellTest

noncomputable section
open MeasureTheory Set LPP.Shape
namespace KpzJumpAudit.FiniteLPP

/-- The cell test bound can be made arbitrarily small by the explicit
choice q=r², K=r⁴, η=r⁵. No scale-dependent loss is hidden in choosing
the constants. -/
theorem cell_bound_numeric (r C : ℝ) (hr : 10≤r) (hC : 0≤C) :
    4*(16*r^2*(8/(r^5/2))) +
      2*(4*(16*(2*(r^2*(8/(r^5/2))+
        2*(C*(4*(r^5+4+2+r^5/2)+8))/((r^4-1)*(4*r^2))+
        Real.sqrt (64*C/((r^4-1)*(4*r^2))))))) ≤
      20000*(1+C)/r := by
  have hr0 : 0<r := by linarith
  have hr1 : 1≤r := by linarith
  have hr2 : 2≤r^4 := (by linarith : 2≤r).trans (by
    simpa only [pow_one] using pow_le_pow_right₀ hr1 (by norm_num : 1≤4))
  have hpow : 32≤r^5 := by
    have H := pow_le_pow_left₀ (by norm_num : 0≤(10:ℝ)) hr 5
    norm_num at H
    linarith
  have hpow3 : r≤r^3 := by simpa only [pow_one] using pow_le_pow_right₀ hr1 (by norm_num : 1≤3)
  have hpow6 : r^2≤r^6 := pow_le_pow_right₀ hr1 (by norm_num)
  let den := (r^4-1)*(4*r^2)
  have hden : 2*r^6≤den := by
    unfold den
    have h := mul_le_mul_of_nonneg_right (show r^4/2≤r^4-1 by linarith) (show 0≤4*r^2 by positivity)
    calc
      2*r^6 = (r^4/2)*(4*r^2) := by ring
      _ ≤ _ := h
  have hdpos : 0<den := (by positivity : 0<2*r^6).trans_le hden
  have hfirst : r^2*(8/(r^5/2))≤16/r := by
    have he : r^2*(8/(r^5/2))=16/r^3 := by field_simp <;> ring
    rw [he]
    exact div_le_div_of_nonneg_left (by norm_num) hr0 hpow3
  have hsecond : 2*(C*(4*(r^5+4+2+r^5/2)+8))/den≤7*C/r := by
    have hnum : 2*(C*(4*(r^5+4+2+r^5/2)+8))≤14*C*r^5 := by
      have hh := mul_le_mul_of_nonneg_left (show 4*(r^5+4+2+r^5/2)+8≤7*r^5 by linarith) (show 0≤2*C by positivity)
      nlinarith only [hh]
    calc
      _ ≤ (14*C*r^5)/den := div_le_div_of_nonneg_right hnum hdpos.le
      _ ≤ (14*C*r^5)/(2*r^6) := div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      _ = _ := by field_simp <;> ring
  have hsqrt' : 64*C/den≤32*C/r^2 := by
    have hd := (mul_le_mul_of_nonneg_left hpow6 (by norm_num : (0:ℝ)≤2)).trans hden
    calc
      _ ≤ 64*C/(2*r^2) := div_le_div_of_nonneg_left (by positivity) (by positivity) hd
      _ = _ := by ring
  have hsqrt : Real.sqrt (64*C/den)≤(32*C+1)/r := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity,?_⟩
    refine hsqrt'.trans ?_
    have hsq : 32*C≤(32*C+1)^2 := by nlinarith [sq_nonneg (32*C)]
    calc
      32*C/r^2 ≤ (32*C+1)^2/r^2 := div_le_div_of_nonneg_right hsq (by positivity)
      _ = ((32*C+1)/r)^2 := by ring
  change 4*(16*r^2*(8/(r^5/2))) + 2*(4*(16*(2*(r^2*(8/(r^5/2))+
    2*(C*(4*(r^5+4+2+r^5/2)+8))/den+Real.sqrt (64*C/den)))))≤_
  have hHigh : 4*(16*r^2*(8/(r^5/2)))≤1024/r := by
    have h := mul_le_mul_of_nonneg_left hfirst (by norm_num : (0:ℝ)≤64)
    calc
      _ = 64*(r^2*(8/(r^5/2))) := by ring
      _ ≤ 64*(16/r) := h
      _ = _ := by ring
  have hFar : 2*(4*(16*(2*(r^2*(8/(r^5/2))+2*(C*(4*(r^5+4+2+r^5/2)+8))/den+
      Real.sqrt (64*C/den))))) ≤ 256*(16/r+7*C/r+(32*C+1)/r) := by linarith only [hfirst,hsecond,hsqrt]
  have hsum := add_le_add hHigh hFar
  refine hsum.trans ?_
  have hnum : 1024+256*(16+7*C+(32*C+1))≤20000*(1+C) := by linarith
  calc
    _ = (1024+256*(16+7*C+(32*C+1)))/r := by ring
    _ ≤ _ := div_le_div_of_nonneg_right hnum hr0.le

theorem cell_parameters_small (C ε : ℝ) (hC : 0≤C) (hε : 0<ε) :
    ∃ r : ℕ, 10≤r ∧
      20000*(1+C)/(r:ℝ)<ε ∧ (3:ℝ)≤(r:ℝ)^4 ∧
      (8:ℝ)<(r:ℝ)^5 ∧ 4*((r:ℝ)^4+1)≤(r:ℝ)^5/2 := by
  obtain ⟨r,hr⟩ := exists_nat_gt (max 10 (20000*(1+C)/ε))
  have hr10 : (10:ℝ)≤r := (le_max_left _ _).trans hr.le
  have hr0 : (0:ℝ)<r := by linarith
  have hpow4 := pow_le_pow_left₀ (by norm_num : 0≤(10:ℝ)) hr10 4
  have hpow5 := pow_le_pow_left₀ (by norm_num : 0≤(10:ℝ)) hr10 5
  norm_num at hpow4 hpow5
  have hr' := (le_max_right _ _).trans_lt hr
  have hsmall : 20000*(1+C)/(r:ℝ)<ε := by
    apply (div_lt_iff₀ hr0).mpr
    exact (div_lt_iff₀ hε).mp hr' |>.trans_eq (by ring)
  refine ⟨r,by exact_mod_cast hr10,hsmall,by linarith,by linarith,?_⟩
  have h := mul_le_mul_of_nonneg_right hr10 (show 0≤(r:ℝ)^4 by positivity)
  have he : (r:ℝ)*(r:ℝ)^4=(r:ℝ)^5 := by ring
  rw [he] at h
  linarith only [h,hpow4]

#print axioms cell_bound_numeric
#print axioms cell_parameters_small
end KpzJumpAudit.FiniteLPP
