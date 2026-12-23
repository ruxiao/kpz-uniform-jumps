import JumpSlopeActualGeometry

noncomputable section
open Classical MeasureTheory Set LPP.Shape LPP.Landscape LPP.Directional
namespace KpzJumpAudit.FiniteLPP

theorem actual_slope_mid_contact_left (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : LPP.ConditionB μ)
    (d x s : ℝ) (hx : x∈Ioo (0:ℝ) 1) (hs : 0≤s)
    (hxδ : d<deriv (simplex μ) x) (hlow : shapeDeficit μ d x≤2*s) :
    let e := (d+deriv (simplex μ) x)/2
    let δ := e-d
    ∃ z∈Ioo (0:ℝ) 1, shapeDeficit μ e z=0 ∧ x≤z ∧
      shapeDeficit μ d z+δ*|x-z|≤2*s ∧
      ∀ y∈Icc (0:ℝ) 1, δ*|y-z|-6*s≤shapeDeficit μ e y := by
  dsimp only
  let e := (d+deriv (simplex μ) x)/2
  let δ := e-d
  have hδ : 0<δ := by unfold δ e;linarith
  have he : e<deriv (simplex μ) x := by unfold e;linarith
  obtain ⟨z,hz,hzero⟩ := actual_deficit_contact_interior μ hμ e
  have hxc : x∈simplexContacts μ (deriv (simplex μ) x) :=
    deriv_contact hμ hx ((simplex_regular hμ).1 _ hx)
  have hxc0 : shapeDeficit μ (deriv (simplex μ) x) x=0 := by
    unfold shapeDeficit
    linarith only [hxc.2]
  have hxz : x≤z := actual_contact_order μ hμ (deriv (simplex μ) x) e x z he
    ⟨hx.1.le,hx.2.le⟩ ⟨hz.1.le,hz.2.le⟩ hxc0 hzero
  have htilt (y : ℝ) : shapeDeficit μ e y=shapeDeficit μ d y-shapeDeficit μ d z+δ*(y-z) := by
    unfold shapeDeficit δ at *
    nlinarith only [hzero]
  have htangent (y : ℝ) (hy : y∈Icc (0:ℝ) 1) :
      shapeDeficit μ d x-2*δ*(y-x)≤shapeDeficit μ d y := by
    have H := actual_deficit_tangent μ hμ d x y hx hy
    have heq : 2*δ=deriv (simplex μ) x-d := by unfold δ e;ring
    rw [heq]
    linarith only [H]
  have hznon := deficit_nonnegative μ hμ d z ⟨hz.1.le,hz.2.le⟩
  have hxnon := deficit_nonnegative μ hμ d x ⟨hx.1.le,hx.2.le⟩
  have h₁ : shapeDeficit μ d z+δ*(z-x)≤2*s := by
    have H := deficit_nonnegative μ hμ e x ⟨hx.1.le,hx.2.le⟩
    rw [htilt] at H
    linarith only [H,hlow]
  have hprod : 0≤δ*(z-x) := mul_nonneg hδ.le (sub_nonneg.mpr hxz)
  have hwidth : δ*(z-x)≤2*s := by linarith
  have hzz : shapeDeficit μ d z≤2*s := by linarith
  refine ⟨z,hz,hzero,hxz,by change shapeDeficit μ d z+δ*|x-z|≤2*s; rw [abs_of_nonpos (sub_nonpos.mpr hxz),neg_sub];exact h₁,?_⟩
  intro y hy
  change δ*|y-z|-6*s≤shapeDeficit μ e y
  rw [htilt]
  rcases le_total y z with hyz|hzy
  · rw [abs_of_nonpos (sub_nonpos.mpr hyz)]
    have H := htangent y hy
    have he' : 2*δ*(y-x)=2*δ*(y-z)+2*(δ*(z-x)) := by ring
    rw [he'] at H
    linarith only [H,hwidth,hzz,hxnon]
  · rw [abs_of_nonneg (sub_nonneg.mpr hzy)]
    linarith only [deficit_nonnegative μ hμ d y hy,hzz,hs]

#print axioms actual_slope_mid_contact_left
end KpzJumpAudit.FiniteLPP
