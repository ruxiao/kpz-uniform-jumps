import JumpActualWidthShared

noncomputable section
open Real
namespace KpzJumpAudit

/-- Scale comparison algebra, with no asymptotic exponent assumptions. -/
theorem width_ratio_algebra (D E : ℝ) (hD : 0<D) (hE : 0<E) :
    ∃ C : ℝ,0<C ∧ ∀ r X Y : ℝ, 1≤r → 0<X → 0≤Y →
      Y^2≤E*X → X≤D*max r Y → X≤C*r := by
  refine ⟨D+D^2*E,by positivity,?_⟩
  intro r X Y hr hX hY hy hx
  rcases le_total Y r with h|h
  · rw [max_eq_left h] at hx
    exact hx.trans (mul_le_mul_of_nonneg_right (by linarith [mul_nonneg (sq_nonneg D) hE.le] : D≤D+D^2*E) (by linarith))
  · rw [max_eq_right h] at hx
    have hh := pow_le_pow_left₀ hX.le hx 2
    rw [mul_pow] at hh
    have h2 := mul_le_mul_of_nonneg_left hy (sq_nonneg D)
    have h3 : X*X≤(D^2*E)*X := by nlinarith only [hh,h2]
    have h4 := (mul_le_mul_iff_left₀ hX).mp h3
    have h5 : D^2*E≤(D+D^2*E)*r := by
      calc
        _ ≤ D+D^2*E := by linarith
        _ ≤ _ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hr (by positivity : 0≤D+D^2*E)
    exact h4.trans h5

theorem time_ratio_of_width_ratio (E C : ℝ) (hE : 0<E) (hC : 0<C)
    (r X Y : ℝ) (hr : 0≤r) (hY : 0≤Y)
    (hYX : Y^2≤E*X) (hX : X≤C*r) :
    Y≤Real.sqrt (E*C)*Real.sqrt r := by
  have hh : Y^2≤(E*C)*r := hYX.trans ((mul_le_mul_of_nonneg_left hX hE.le).trans_eq (by ring))
  rw [← Real.sqrt_mul (by positivity : 0≤E*C)]
  exact (Real.le_sqrt hY (by positivity : 0≤E*C*r)).2 hh

theorem scale_power_lower (C D : ℝ) (hC : 0<C) (hD : 0<D)
    (T W A : ℝ) (hT : 0≤T) (hW : 0≤W) (hA : 0≤A)
    (h₁ : T≤C*W*A^2) (h₂ : W≤D*A^2) :
    Real.sqrt (Real.sqrt (T/(C*D)))≤A := by
  have H := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₂ hC.le) (sq_nonneg A)
  have h : T≤C*D*A^4 := by nlinarith only [H,h₁]
  have h' : T/(C*D)≤A^4 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hs := Real.sqrt_le_sqrt h'
  rw [show A^4=(A^2)^2 by ring,Real.sqrt_sq (sq_nonneg A)] at hs
  have hh := Real.sqrt_le_sqrt hs
  simpa only [Real.sqrt_sq hA] using hh

#print axioms width_ratio_algebra
#print axioms time_ratio_of_width_ratio
#print axioms scale_power_lower
end KpzJumpAudit
