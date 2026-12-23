import JumpShapeWidth
import JumpSlopeSensitivityGeometry
import LPP.Directional.CostShape
import Mathlib.Analysis.Calculus.LocalExtr.Basic

noncomputable section
open Classical MeasureTheory Set LPP.Shape LPP.Landscape LPP.Directional
namespace KpzJumpAudit.FiniteLPP

theorem simplex_zero_mean (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : LPP.ConditionB μ) :
    simplex μ 0=∫ x,x ∂μ := by
  simpa [simplex,crossSection] using crossSection_zero hμ

theorem simplex_one_mean (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : LPP.ConditionB μ) :
    simplex μ 1=∫ x,x ∂μ := by
  simpa [simplex] using realShape_unit hμ

/-- A true finite-slope contact is interior by strict supporting-plane
coefficients, irrespective of uniqueness or curvature. -/
theorem actual_deficit_contact_interior (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : LPP.ConditionB μ)
    (d : ℝ) : ∃ z∈Ioo (0:ℝ) 1,shapeDeficit μ d z=0 := by
  obtain ⟨z,hz,hzero⟩ := deficit_contact μ hμ d
  have h0 : 0<z := lt_of_le_of_ne hz.1 (by
    intro he
    rw [←he,shapeDeficit,mul_zero,add_zero,simplex_zero_mean μ hμ] at hzero
    linarith only [hzero,mean_lt_intercept hμ d])
  have h1 : z<1 := lt_of_le_of_ne hz.2 (by
    intro he
    rw [he,shapeDeficit,mul_one,simplex_one_mean μ hμ] at hzero
    have := mean_lt_label hμ d
    unfold label at this
    linarith)
  exact ⟨z,⟨h0,h1⟩,hzero⟩

/-- Ordered contacts follow only from the two supporting inequalities.
Higher slope corresponds to smaller horizontal displacement. -/
theorem actual_contact_order (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : LPP.ConditionB μ)
    (d e x z : ℝ) (hde : e<d) (hx : x∈Icc (0:ℝ) 1) (hz : z∈Icc (0:ℝ) 1)
    (hxd : shapeDeficit μ d x=0) (hze : shapeDeficit μ e z=0) : x≤z := by
  have H₁ := deficit_nonnegative μ hμ d z hz
  have H₂ := deficit_nonnegative μ hμ e x hx
  unfold shapeDeficit at *
  by_contra! h
  have H := mul_pos (sub_pos.mpr hde) (sub_pos.mpr h)
  nlinarith only [H,H₁,H₂,hxd,hze]

theorem actual_deficit_tangent (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : LPP.ConditionB μ)
    (d x y : ℝ) (hx : x∈Ioo (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) :
    shapeDeficit μ d x+(d-deriv (simplex μ) x)*(y-x)≤shapeDeficit μ d y := by
  have hc := deriv_contact hμ hx ((simplex_regular hμ).1 _ hx)
  have H := deficit_nonnegative μ hμ (deriv (simplex μ) x) y hy
  have H' := hc.2
  change simplex μ x-deriv (simplex μ) x*x=intercept (simplex μ) (deriv (simplex μ) x) at H'
  unfold shapeDeficit at H ⊢
  linarith only [H,H']

/-- The exact actual ψ_d, ψ_e contact geometry for one side of §17.2.
The proof uses an arbitrary contact of the intermediate slope; it
does not assume differentiability of the intercept or strict concavity. -/
theorem actual_slope_mid_contact_right (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : LPP.ConditionB μ)
    (d x s : ℝ) (hx : x∈Ioo (0:ℝ) 1) (hs : 0≤s)
    (hxδ : deriv (simplex μ) x<d) (hlow : shapeDeficit μ d x≤2*s) :
    let e := (d+deriv (simplex μ) x)/2
    let δ := d-e
    ∃ z∈Ioo (0:ℝ) 1, shapeDeficit μ e z=0 ∧ z≤x ∧
      shapeDeficit μ d z+δ*|x-z|≤2*s ∧
      ∀ y∈Icc (0:ℝ) 1, δ*|y-z|-6*s≤shapeDeficit μ e y := by
  dsimp only
  let e := (d+deriv (simplex μ) x)/2
  let δ := d-e
  have hδ : 0<δ := by unfold δ e;linarith
  have he : deriv (simplex μ) x<e := by unfold e;linarith
  obtain ⟨z,hz,hzero⟩ := actual_deficit_contact_interior μ hμ e
  have hxc : x∈simplexContacts μ (deriv (simplex μ) x) :=
    deriv_contact hμ hx ((simplex_regular hμ).1 _ hx)
  have hxc0 : shapeDeficit μ (deriv (simplex μ) x) x=0 := by
    unfold shapeDeficit
    linarith only [hxc.2]
  have hxz : z≤x := actual_contact_order μ hμ e (deriv (simplex μ) x) z x he
    ⟨hz.1.le,hz.2.le⟩ ⟨hx.1.le,hx.2.le⟩ hzero hxc0
  have htilt (y : ℝ) : shapeDeficit μ e y=shapeDeficit μ d y-shapeDeficit μ d z-δ*(y-z) := by
    unfold shapeDeficit δ at *
    nlinarith only [hzero]
  have htangent (y : ℝ) (hy : y∈Icc (0:ℝ) 1) :
      shapeDeficit μ d x+2*δ*(y-x)≤shapeDeficit μ d y := by
    have H := actual_deficit_tangent μ hμ d x y hx hy
    have heq : 2*δ=d-deriv (simplex μ) x := by unfold δ e;ring
    simpa only [heq] using H
  have hznon := deficit_nonnegative μ hμ d z ⟨hz.1.le,hz.2.le⟩
  have hxnon := deficit_nonnegative μ hμ d x ⟨hx.1.le,hx.2.le⟩
  have h₁ : shapeDeficit μ d z+δ*(x-z)≤2*s := by
    have H := deficit_nonnegative μ hμ e x ⟨hx.1.le,hx.2.le⟩
    rw [htilt] at H
    linarith only [H,hlow]
  have hprod : 0≤δ*(x-z) := mul_nonneg hδ.le (sub_nonneg.mpr hxz)
  have hwidth : δ*(x-z)≤2*s := by linarith
  have hzz : shapeDeficit μ d z≤2*s := by linarith
  refine ⟨z,hz,hzero,hxz,by rw [abs_of_nonneg (sub_nonneg.mpr hxz)];exact h₁,?_⟩
  intro y hy
  change δ*|y-z|-6*s≤shapeDeficit μ e y
  rw [htilt]
  rcases le_total y z with hyz|hzy
  · rw [abs_of_nonpos (sub_nonpos.mpr hyz)]
    linarith only [deficit_nonnegative μ hμ d y hy,hzz,hs]
  · rw [abs_of_nonneg (sub_nonneg.mpr hzy)]
    have H := htangent y hy
    have he' : 2*δ*(y-x)=2*δ*(y-z)-2*(δ*(x-z)) := by ring
    rw [he'] at H
    linarith only [H,hwidth,hzz,hxnon]

#print axioms actual_deficit_contact_interior
#print axioms actual_contact_order
#print axioms actual_slope_mid_contact_right
end KpzJumpAudit.FiniteLPP
