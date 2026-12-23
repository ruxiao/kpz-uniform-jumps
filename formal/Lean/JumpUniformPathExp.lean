import JumpUniformExp

noncomputable section
open Classical MeasureTheory Set Real ProbabilityTheory LPP LPP.Shape LPP.Landscape
namespace KpzJumpAudit
theorem uniform_path_exp {x y : Site} (p : LPP.Path x y) :
    (∫ ω, Real.exp (4*(p.departure ω - p.length)) ∂iid uniformWeights) ≤ (1/4:ℝ)^p.length := by
  let X (v : Site) (ω : Site → ℝ) := ω v - 1
  have hm (v : Site) : Measurable (X v) := (measurable_pi_apply _).sub measurable_const
  have hi : iIndepFun X (iid uniformWeights) :=
    iIndepFun_infinitePi (P := fun _ : Site ↦ uniformWeights) (X := fun _ r ↦ r - 1)
      (fun _ => measurable_id.sub measurable_const)
  have h := hi.mgf_sum (t := 4) hm p.departureSites
  have hx (v : Site) : mgf (X v) (iid uniformWeights) 4 = ∫ t, Real.exp (4*(t-1)) ∂uniformWeights := by
    have H := measurePreserving_eval_infinitePi (fun _ : Site => uniformWeights) v
    have he := integral_map_of_stronglyMeasurable H.measurable
      (μ := iid uniformWeights) (f := fun t : ℝ => Real.exp (4*(t-1))) (by fun_prop)
    rw [show (iid uniformWeights).map (Function.eval v) = uniformWeights from H.map_eq] at he
    exact he.symm
  have he : (∑ v ∈ p.departureSites, X v) = fun ω => p.departure ω - p.length := by
    funext ω
    simp [X, Finset.sum_sub_distrib, p.departure_eq_sum_sites, p.card_departureSites]
  rw [he] at h
  simp_rw [hx] at h
  rw [Finset.prod_const, p.card_departureSites] at h
  unfold mgf at h
  rw [h]
  exact pow_le_pow_left₀ (integral_nonneg (fun _ => le_of_lt (Real.exp_pos _))) uniform_exp_integral _
#print axioms uniform_path_exp
end KpzJumpAudit
