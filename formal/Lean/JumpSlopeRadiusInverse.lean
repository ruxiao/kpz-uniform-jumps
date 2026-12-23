import JumpNeighborContactBasic

noncomputable section
open Classical Set LPP.Shape
namespace KpzJumpAudit.FiniteLPP

/-- If derivatives at the two endpoints move by at least η, all
slopes in the radius η/2 have their unique contacts within R. -/
theorem uniform_slope_radius_inverse (d f R η : ℝ) (hR:0<R) (hη:0<η)
    (hlo:uniformContact d-R∈Ioo (0:ℝ) 1)
    (hhi:uniformContact d+R∈Ioo (0:ℝ) 1)
    (HL:η≤|deriv (simplex LPP.uniformWeights) (uniformContact d-R)-d|)
    (HR:η≤|deriv (simplex LPP.uniformWeights) (uniformContact d+R)-d|)
    (hf:|f-d|≤η/2) :
    |uniformContact f-uniformContact d|≤R := by
  let v := uniformContact d
  let g' := deriv (simplex LPP.uniformWeights)
  have hv := uniform_contact_interior d
  have hfI := uniform_contact_interior f
  have hL : d<g' (v-R) := by
    have H := uniform_deriv_strictAnti hlo hv (show v-R<v by linarith)
    simpa only [uniform_contact_deriv] using H
  have hH : g' (v+R)<d := by
    have H := uniform_deriv_strictAnti hv hhi (show v<v+R by linarith)
    simpa only [uniform_contact_deriv] using H
  change η≤|g' (v-R)-d| at HL
  change η≤|g' (v+R)-d| at HR
  rw [abs_of_nonneg (sub_nonneg.mpr hL.le)] at HL
  rw [abs_of_nonpos (sub_nonpos.mpr hH.le)] at HR
  have hf' := abs_le.mp hf
  rw [abs_le]
  constructor
  · by_contra! H
    have H' := uniform_deriv_strictAnti hfI hlo (show uniformContact f<v-R by linarith)
    change g' (v-R)<g' (uniformContact f) at H'
    have he : g' (uniformContact f)=f := uniform_contact_deriv f
    rw [he] at H'
    linarith only [H',hf'.2,HL,hη]
  · by_contra! H
    have H' := uniform_deriv_strictAnti hhi hfI (show v+R<uniformContact f by linarith)
    change g' (uniformContact f)<g' (v+R) at H'
    have he : g' (uniformContact f)=f := uniform_contact_deriv f
    rw [he] at H'
    linarith only [H',hf'.1,HR,hη]

#print axioms uniform_slope_radius_inverse
end KpzJumpAudit.FiniteLPP
