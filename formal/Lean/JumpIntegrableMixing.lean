import JumpMixingApprox

noncomputable section
open Classical MeasureTheory Set ProbabilityTheory Filter Topology LPP LPP.LowerTail
namespace KpzJumpAudit
set_option maxHeartbeats 1500000

theorem exists_simple_L1 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (f : Ω→ℝ) (hm : Measurable f) (hi : Integrable f P) (ε : ℝ) (hε : 0<ε) :
    ∃ s : SimpleFunc Ω ℝ, (∫ ω,|f ω-s ω| ∂P)<ε := by
  let s (n : ℕ) := SimpleFunc.approxOn f hm Set.univ 0 (by simp) n
  have ht : Tendsto (fun n=>∫ ω,|f ω-s n ω| ∂P) atTop (𝓝 0) := by
    rw [←integral_zero (α:=Ω) (μ:=P) (G:=ℝ)]
    apply tendsto_integral_of_dominated_convergence (fun ω=>|f ω|)
    · exact fun n=> (continuous_abs.measurable.comp (hm.sub (s n).measurable)).aestronglyMeasurable
    · exact hi.abs
    · intro n
      apply Eventually.of_forall
      intro ω
      rw [Real.norm_eq_abs,abs_abs,abs_sub_comm]
      have H := SimpleFunc.edist_approxOn_le hm (s:=Set.univ) (y₀:=0) (by simp) ω n
      rw [edist_dist,edist_dist,ENNReal.ofReal_le_ofReal_iff (dist_nonneg),Real.dist_eq,Real.dist_eq,
        zero_sub,abs_neg] at H
      exact H
    · apply Eventually.of_forall
      intro ω
      have H := SimpleFunc.tendsto_approxOn hm (s:=Set.univ) (y₀:=0) (by simp) (x:=ω) (by simp)
      have H' := (tendsto_const_nhds (x:=f ω)).sub H
      simpa using H'.abs
  obtain ⟨n,hn⟩ := (ht.eventually (eventually_lt_nhds hε)).exists
  exact ⟨s n,hn⟩

theorem simple_bound {Ω : Type*} [MeasurableSpace Ω] (s : SimpleFunc Ω ℝ) :
    ∃ C : ℝ, 0≤C ∧ ∀ ω, |s ω|≤C := by
  let C := ∑ a ∈ s.range, |a|
  refine ⟨C,Finset.sum_nonneg (fun _ _=>abs_nonneg _),?_⟩
  intro ω
  exact Finset.single_le_sum (fun _ _=>abs_nonneg _) (s.mem_range_self ω)

theorem moving_halfTurn_integrable_mixing (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (z : ℕ→Site) (hz : escapesFinite z) (f g : FieldΩ→ℝ)
    (hf : Measurable f) (hg : Measurable g) (hig : Integrable g (iid μ))
    {C : ℝ} (hC : 0≤C) (hb : ∀ ω,|f ω|≤C) :
    ExpMix (iid μ) z f g := by
  let P := iid μ
  have hif := integrable_bounded_test (P:=P) hf hb
  have simpleRight (b : SimpleFunc FieldΩ ℝ) : ExpMix P z f b := by
    obtain ⟨D,hD,hDb⟩ := simple_bound b
    have hib : Integrable b P := b.integrable_of_isFiniteMeasure
    unfold ExpMix
    apply uniform_approx_tendsto
    intro ε hε
    obtain ⟨a,ha⟩ := exists_simple_L1 P f hf hif (ε/(D+1)) (by positivity)
    have hia : Integrable a P := a.integrable_of_isFiniteMeasure
    have hsmall : D*(∫ ω,|f ω-a ω| ∂P)<ε := by
      have H := (lt_div_iff₀ (by positivity : 0<D+1)).mp ha
      have hn : 0≤∫ ω,|f ω-a ω| ∂P := integral_nonneg (fun _=>abs_nonneg _)
      nlinarith
    refine ⟨_,_,moving_halfTurn_simple_mixing μ z hz a b,?_,?_⟩
    · intro n
      rw [Real.dist_eq]
      exact (left_mixing_error μ f a b hif hia b.measurable hD hDb _).trans_lt hsmall
    · rw [Real.dist_eq,abs_sub_comm,mul_comm (∫ ω,a ω ∂P),mul_comm (∫ ω,f ω ∂P)]
      exact (expectation_product_error hif hia hD (abs_expectation_le_bound b.measurable hDb)).trans_lt hsmall
  unfold ExpMix
  apply uniform_approx_tendsto
  intro ε hε
  obtain ⟨b,hb'⟩ := exists_simple_L1 P g hg hig (ε/(C+1)) (by positivity)
  have hib : Integrable b P := b.integrable_of_isFiniteMeasure
  have hsmall : C*(∫ ω,|g ω-b ω| ∂P)<ε := by
    have H := (lt_div_iff₀ (by positivity : 0<C+1)).mp hb'
    have hn : 0≤∫ ω,|g ω-b ω| ∂P := integral_nonneg (fun _=>abs_nonneg _)
    nlinarith
  refine ⟨_,_,simpleRight b,?_,?_⟩
  · intro n
    rw [Real.dist_eq]
    exact (right_mixing_error μ f g b hf hig hib hC hb _).trans_lt hsmall
  · rw [Real.dist_eq,abs_sub_comm]
    exact (expectation_product_error hig hib hC (abs_expectation_le_bound hf hb)).trans_lt hsmall

#print axioms exists_simple_L1
#print axioms moving_halfTurn_integrable_mixing
end KpzJumpAudit
