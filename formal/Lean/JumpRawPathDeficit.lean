import LPP.LowerTail.PathMass
import LPP.Model.Quantile
import LPP.Shape.EntropyPath

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
namespace KpzJumpAudit

def rawDeficit (x : ℝ) := max 0 (1-x)

theorem rawDeficit_measurable : Measurable rawDeficit :=
  measurable_const.max (measurable_const.sub measurable_id)

theorem rawDeficit_laplace (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : LPP.ConditionB μ) :
    ∃ L : ℝ,0<L ∧ (∫ x,Real.exp (-L*rawDeficit x) ∂μ)<1/4 := by
  haveI := hμ.nullSingleton
  let g := fun n : ℕ ↦ fun x ↦ Real.exp (-(n:ℝ)*rawDeficit x)
  have hg (n : ℕ) : Measurable (g n) := (measurable_const.mul rawDeficit_measurable).exp
  have hb (n : ℕ) : ∀ᵐ x ∂μ,‖g n x‖≤(1:ℝ) := by
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg n)) (le_max_left ..)
  have hpos : ∀ᵐ x ∂μ,0<rawDeficit x := by
    have h : ∀ᵐ x ∂μ,x∈Icc (0:ℝ) 1 := by rw [←hμ.support];exact Measure.support_mem_ae
    filter_upwards [h,μ.ae_ne 1] with x hx hne
    exact (sub_pos.mpr (lt_of_le_of_ne hx.2 hne)).trans_le (le_max_right _ _)
  have hl : ∀ᵐ x ∂μ,Tendsto (fun n => g n x) atTop (𝓝 0) := by
    filter_upwards [hpos] with x hx
    simpa only [g,neg_mul,Function.comp_def] using Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_mul_const hx)
  have h := tendsto_integral_of_dominated_convergence (μ := μ) (F := g) (f := fun _ => 0)
    (fun _ => 1) (fun n => (hg n).aestronglyMeasurable) (integrable_const _) hb hl
  rw [integral_zero] at h
  obtain ⟨n,hn,hn'⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (h.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/4)))).exists
  exact ⟨n,by exact_mod_cast hn,hn'⟩

theorem departureSites_initialSet {x y : LPP.Site} (p : LPP.Path x y) :
    p.departureSites∈LPP.LowerTail.initialSiteSets p.length x := by
  induction p with
  | nil => simp [LPP.Path.departureSites,LPP.Path.length,LPP.LowerTail.initialSiteSets]
  | @cons x z y e p ih =>
    rw [LPP.Path.length,LPP.LowerTail.mem_initialSiteSets_succ]
    exact ⟨z,e,p.departureSites,ih,rfl⟩

/-- Exact Laplace transform for a specified set of distinct sites. -/
theorem rawDeficit_mgf (μ : Measure ℝ) [IsProbabilityMeasure μ] (S : Finset LPP.Site) (L : ℝ) :
    (∫ ω,Real.exp (-L*∑ v ∈ S,rawDeficit (ω v)) ∂LPP.iid μ)=
      (∫ x,Real.exp (-L*rawDeficit x) ∂μ)^S.card := by
  let X := fun v : LPP.Site => fun ω : LPP.Site→ℝ => rawDeficit (ω v)
  have hi : iIndepFun X (LPP.iid μ) :=
    iIndepFun_infinitePi (P := fun _ : LPP.Site => μ) (X := fun _ => rawDeficit) (fun _ => rawDeficit_measurable)
  have hx (v : LPP.Site) : Measurable (X v) := rawDeficit_measurable.comp (measurable_pi_apply v)
  have he (v : LPP.Site) : mgf (X v) (LPP.iid μ) (-L)=∫ x,Real.exp (-L*rawDeficit x) ∂μ := by
    have hv := measurePreserving_eval_infinitePi (fun _ : LPP.Site => μ) v
    have hy := integral_map_of_stronglyMeasurable hv.measurable (μ := LPP.iid μ)
      (f := fun x => Real.exp (-L*rawDeficit x)) (measurable_const.mul rawDeficit_measurable).exp.stronglyMeasurable
    rw [show (LPP.iid μ).map (Function.eval v)=μ from hv.map_eq] at hy
    exact hy.symm
  have h := hi.mgf_sum (t := -L) hx S
  simp_rw [he,Finset.prod_const] at h
  simpa only [mgf,Finset.sum_apply,X] using h

#print axioms rawDeficit_laplace
#print axioms departureSites_initialSet
#print axioms rawDeficit_mgf
end KpzJumpAudit
