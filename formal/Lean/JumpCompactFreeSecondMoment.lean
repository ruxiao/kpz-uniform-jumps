import JumpFreeTubeBoundShared
import JumpFreeLowerMoment
import JumpSquareMoment

noncomputable section
open MeasureTheory Set LPP.Shape
namespace KpzJumpAudit.FiniteLPP

/-- The unpadded actual free maximum has a uniform second moment on the
scale A_T. Both tails are proved in the true iid finite model. -/
theorem conditionB_freeScore_second_moment_bounded (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : LPP.ConditionB μ) (D : ℝ) (hD : 0≤D) (r : ℕ) (hr : 10≤r)
    (Hstrip : ∀ d : ℝ,|LPP.Landscape.intercept (simplex μ) d|+|d|≤D → SharedStripBound μ d r) :
    ∃ C : ℝ, 0<C ∧ ∀ d : ℝ,|LPP.Landscape.intercept (simplex μ) d|+|d|≤D→∀ T : ℕ, 0<T →
      let b := LPP.Landscape.intercept (simplex μ) d
      let A := timeScale T (μ : Measure ℝᵒᵈ) b d
      (∫ ω, (freeScore T ω b d)^2 ∂(Measure.infinitePi fun _ : Site T => (μ : Measure ℝᵒᵈ)))≤C*A^2 := by
  letI hdual : IsProbabilityMeasure (μ : Measure ℝᵒᵈ) := inferInstanceAs (IsProbabilityMeasure μ)
  have hr0 : (0:ℝ)<r := by exact_mod_cast (show 0<r by omega)
  let K := (r:ℝ)^4
  let κ := (r:ℝ)^5/(16*(8*(r:ℝ)^2+1))
  let rate := Real.log 100/(3*(r:ℝ)^5)
  have hκ : 0<κ := by unfold κ;positivity
  have hrate : 0<rate := by unfold rate;positivity
  let rate' := 1/(32*(23+D))
  have hrate' : 0<rate' := by unfold rate'; positivity
  let ρ := min rate rate'
  have hρ : 0<ρ := lt_min hrate hrate'
  let B := 300+Real.exp (1/2)
  have hB : 0≤B := by unfold B; positivity
  obtain ⟨C,hC,hC'⟩ := square_moment_from_exp_tail ρ B hρ hB
  refine ⟨C,hC,?_⟩
  intro d hd' T hT
  let b := LPP.Landscape.intercept (simplex μ) d
  obtain ⟨_,_,hstrip⟩ := conditionB_freePathExcess_shared μ hμ d r (Hstrip d hd')
  dsimp only
  let A := timeScale T (μ : Measure ℝᵒᵈ) b d
  let P : Measure (Site T → ℝᵒᵈ) := Measure.infinitePi (fun _ : Site T => (μ : Measure ℝᵒᵈ))
  letI hP : IsProbabilityMeasure P := inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi (fun _ : Site T => μ)))
  let X (ω : Site T → ℝᵒᵈ) := freeScore T ω b d/A
  have hA : 0<A := (by norm_num : (0:ℝ)<1).trans_le (timeScale_ge_one T _ b d)
  have hμ' : ∀ᵐ w ∂(μ : Measure ℝᵒᵈ),0≤OrderDual.ofDual w ∧ OrderDual.ofDual w≤1 := by
    change ∀ᵐ w ∂μ,w∈Icc (0:ℝ) 1
    rw [←hμ.support]; exact Measure.support_mem_ae
  have hXm : Measurable X := (freeScore_measurable T b d).div_const A
  have hXabs : Measurable (fun ω => |X ω|) := by simpa only [Real.norm_eq_abs] using hXm.norm
  have hi : Integrable (fun ω => Real.exp (ρ/2*|X ω|)) P := by
    refine Integrable.of_bound ((measurable_const.mul hXabs).exp).aestronglyMeasurable
      (Real.exp (ρ/2*((T:ℝ)*(1+|b|+|d|)/A))) ?_
    filter_upwards [@bounded_weights_ae T (μ : Measure ℝᵒᵈ) hdual hμ'] with ω hω
    rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_le_exp]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    unfold X
    rw [abs_div,abs_of_pos hA]
    obtain ⟨y,hy⟩ := freeScore_attained T ω b d
    rw [hy]
    exact div_le_div_of_nonneg_right (endpoint_abs_bound y ω b d hω) hA.le
  have ht (z : ℝ) (hz : 1≤z) : P.real {ω | z < |X ω|}≤B*Real.exp (-ρ*z) := by
    have hsub : {ω | z < |X ω|}⊆{ω | z<X ω} ∪ {ω | X ω< -z} := by
      intro ω hw
      change z < |X ω| at hw
      by_cases h : 0≤X ω
      · rw [abs_of_nonneg h] at hw;exact Or.inl hw
      · rw [abs_of_neg (lt_of_not_ge h)] at hw;exact Or.inr (show X ω < -z by linarith only [hw])
    have hp : P.real {ω | z<X ω}≤300*Real.exp (-rate*z) :=
      (measureReal_mono (μ := P) (freeScore_upper_subset_excess T _ b d K κ z hκ.le)).trans (hstrip T hT z hz)
    have hn : P.real {ω | X ω< -z}≤Real.exp (1/2-rate'*z) := by
      have hneg := freeScore_negative_normalized_tail T μ hμ d z (by linarith)
      have hsub' : {ω | X ω< -z}⊆{ω | freeScore T ω b d≤-z*A} := by
        intro ω hw
        exact ((div_lt_iff₀ hA).mp hw).le
      refine (measureReal_mono (μ := P) hsub').trans ?_
      change P.real {ω | freeScore T ω b d ≤ -z*A} ≤
        Real.exp (1/2-z/(32*(23+|b|+|d|))) at hneg
      have hh : rate'*z≤z/(32*(23+|b|+|d|)) := by
        unfold rate'
        rw [div_mul_eq_mul_div,one_mul]
        exact div_le_div_of_nonneg_left (by linarith) (by positivity) (by linarith only [hd'])
      exact hneg.trans (Real.exp_le_exp.mpr (by linarith only [hh]))
    have hz0 : 0≤z := by linarith only [hz]
    have he1 : Real.exp (-rate*z)≤Real.exp (-ρ*z) := by
      rw [Real.exp_le_exp,neg_mul,neg_mul]
      exact neg_le_neg (mul_le_mul_of_nonneg_right (show ρ≤rate from min_le_left _ _) hz0)
    have he2 : Real.exp (-rate'*z)≤Real.exp (-ρ*z) := by
      rw [Real.exp_le_exp,neg_mul,neg_mul]
      exact neg_le_neg (mul_le_mul_of_nonneg_right (show ρ≤rate' from min_le_right _ _) hz0)
    rw [sub_eq_add_neg,Real.exp_add,←neg_mul] at hn
    refine (measureReal_mono (μ := P) hsub).trans ((measureReal_union_le _ _).trans ?_)
    unfold B
    nlinarith only [hp,hn,mul_le_mul_of_nonneg_left he1 (by norm_num : (0:ℝ)≤300),
      mul_le_mul_of_nonneg_left he2 (Real.exp_pos (1/2)).le]
  obtain ⟨hXi,hXm2⟩ := hC' P X hi hXm ht
  have he : (∫ ω,(freeScore T ω b d)^2 ∂P) = A^2*(∫ ω,(X ω)^2 ∂P) := by
    rw [←integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun ω => by unfold X;field_simp
  change (∫ ω,(freeScore T ω b d)^2 ∂P)≤C*A^2
  rw [he]
  exact (mul_le_mul_of_nonneg_left hXm2 (sq_nonneg A)).trans_eq (by ring)

#print axioms conditionB_freeScore_second_moment_bounded
end KpzJumpAudit.FiniteLPP
