import JumpRawPathDeficit

noncomputable section
open MeasureTheory ProbabilityTheory Set LPP LPP.LowerTail
namespace KpzJumpAudit

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {m : ℤ} {L c : ℝ}
def rawPathBad (μ : Measure ℝ) [IsProbabilityMeasure μ] (m : ℤ) (c : ℝ) : Set (Site → ℝ) :=
  ⋃ S ∈ initialSiteSets m.toNat 0,{ω | ∑ v ∈ S,rawDeficit (ω v)<c*m}

theorem rawDeficit_sum_lower_tail (μ : Measure ℝ) [IsProbabilityMeasure μ] (hL : 0 < L)
    (ht : (∫ x, Real.exp (-L * rawDeficit x) ∂μ) ≤ 1 / 4) (S : Finset Site) (a : ℝ) :
    Real.exp (-L * a) * (iid μ).real {ω | ∑ v ∈ S, rawDeficit (ω v) < a} ≤
      (1 / 4 : ℝ) ^ S.card := by
  let X (ω : Site → ℝ) := Real.exp (-L * ∑ v ∈ S, rawDeficit (ω v))
  have hx : Measurable X :=
    (measurable_const.mul (S.measurable_sum fun v _ =>
      rawDeficit_measurable.comp (measurable_pi_apply v))).exp
  have hi : Integrable X (iid μ) := by
    refine Integrable.of_bound hx.aestronglyMeasurable 1 (ae_of_all _ fun ω => ?_)
    unfold X
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hL.le)
      (Finset.sum_nonneg fun _ _ => le_max_left _ _)
  have hm := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => (Real.exp_pos _).le)
    hi (Real.exp (-L * a))
  refine le_trans ?_ (hm.trans ((rawDeficit_mgf μ S L).le.trans
    (pow_le_pow_left₀ (integral_nonneg fun _ => (Real.exp_pos _).le) ht _)))
  refine mul_le_mul_of_nonneg_left (measureReal_mono ?_) (Real.exp_pos _).le
  intro ω hω
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (le_of_lt hω) (neg_nonpos.mpr hL.le))

private theorem exp_path_rate (hL : 0 < L) (n : ℕ) :
    (2 : ℝ) ^ n * (1 / 4 : ℝ) ^ n =
      Real.exp (-L * (Real.log 2 / 2 / L * n)) * Real.exp (-(Real.log 2 / 2) * n) := by
  rw [← mul_pow, ← Real.exp_add, show -L * (Real.log 2 / 2 / L * n) +
      -(Real.log 2 / 2) * n = (n : ℝ) * -Real.log 2 by
        rw [← mul_assoc, neg_mul, mul_div_cancel₀ _ hL.ne']
        ring, Real.exp_nat_mul, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  norm_num

/-- A single exponentially small exceptional set, uniform over path choices. -/
theorem rawPathBad_le (μ : Measure ℝ) [IsProbabilityMeasure μ] (hL : 0 < L)
    (ht : (∫ x, Real.exp (-L * rawDeficit x) ∂μ) ≤ 1 / 4) (hm : 0 < m) :
    (iid μ).real (rawPathBad μ m (Real.log 2 / 2 / L)) ≤ Real.exp (-(Real.log 2 / 2) * m) := by
  let a : ℝ := Real.log 2 / 2 / L * m
  let A := initialSiteSets m.toNat 0
  let E := fun S : Finset Site => {ω : Site → ℝ | ∑ v ∈ S, rawDeficit (ω v) < a}
  apply le_of_mul_le_mul_left _ (Real.exp_pos (-L * a))
  calc
    _ ≤ Real.exp (-L * a) * ∑ S ∈ A, (iid μ).real (E S) :=
      mul_le_mul_of_nonneg_left (measureReal_biUnion_finset_le A E) (Real.exp_pos _).le
    _ ≤ ∑ _S ∈ A, (1 / 4 : ℝ) ^ m.toNat := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun S hS => ?_
      simpa only [(initialSiteSets_spec hS).1] using rawDeficit_sum_lower_tail μ hL ht S a
    _ ≤ (2 : ℝ) ^ m.toNat * (1 / 4 : ℝ) ^ m.toNat := by
      rw [Finset.sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast card_initialSiteSets_le m.toNat 0
    _ = _ := by
      rw [exp_path_rate hL, ← Int.cast_natCast, Int.toNat_of_nonneg hm.le]

theorem exists_rawPathMass (hμ : ConditionB μ) :
    ∃ c₀ c : ℝ, 0 < c₀ ∧ 0 < c ∧ ∀ m : ℤ, 0 < m →
      (iid μ).real (rawPathBad μ m c₀) ≤ Real.exp (-c * m) := by
  obtain ⟨L, hL, ht⟩ := rawDeficit_laplace μ hμ
  have h : 0 < Real.log 2 / 2 := half_pos (Real.log_pos (by norm_num))
  exact ⟨_, _, div_pos h hL, h, fun _ hm => rawPathBad_le μ hL ht.le hm⟩


#print axioms exists_rawPathMass
end KpzJumpAudit
namespace KpzJumpAudit
open LPP LPP.LowerTail

/-- No exceptional path is selected after observing the weights:
all departure paths of length n simultaneously lose linear raw mass,
and the arrival correction is at most one. -/
theorem raw_arrival_bound_from_notMem (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (n : ℕ) (c : ℝ) (ω : Site → ℝ)
    (hω : ∀ v,ω v∈Icc (0:ℝ) 1) (hbad : ω∉rawPathBad μ n c)
    {y : Site} (p : LPP.Path 0 y) (hp : p.length=n) :
    p.arrival ω≤(1-c)*(n:ℝ)+1 := by
  have hd := departureSites_initialSet p
  rw [hp] at hd
  have hsum : c*(n:ℝ)≤∑ v ∈ p.departureSites,rawDeficit (ω v) := by
    apply le_of_not_gt
    intro h
    apply hbad
    unfold rawPathBad
    rw [Int.toNat_natCast]
    exact mem_iUnion.mpr ⟨p.departureSites,mem_iUnion.mpr ⟨hd,by exact_mod_cast h⟩⟩
  have hEq : (∑ v ∈ p.departureSites,rawDeficit (ω v))=(n:ℝ)-p.departure ω := by
    calc
      _ = ∑ v ∈ p.departureSites,(1-ω v) := by
        apply Finset.sum_congr rfl
        intro v _
        unfold rawDeficit
        rw [max_eq_right (sub_nonneg.mpr (hω v).2)]
      _ = _ := by rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,p.card_departureSites,hp,p.departure_eq_sum_sites];ring
  rw [hEq] at hsum
  rw [p.arrival_eq_departure]
  nlinarith only [hsum,(hω y).2,(hω 0).1]

#print axioms raw_arrival_bound_from_notMem
end KpzJumpAudit
