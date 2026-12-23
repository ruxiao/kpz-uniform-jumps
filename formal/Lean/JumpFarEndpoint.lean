import JumpSecant

noncomputable section
open MeasureTheory Set
namespace KpzJumpAudit.FiniteLPP
open LPP.Shape

theorem quadratic_probability_bound (x a b c : ℝ) (hx : 0 ≤ x) (ha : 0 < a)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (h : a*x^2 ≤ b*x+c) :
    x ≤ 2*b/a+Real.sqrt (2*c/a) := by
  by_cases hsmall : x ≤ 2*b/a
  · exact hsmall.trans (le_add_of_nonneg_right (Real.sqrt_nonneg _))
  · have hx' : 0 < x := (by positivity : 0 ≤ 2*b/a).trans_lt (lt_of_not_ge hsmall)
    have hlarge : 2*b < x*a := (div_lt_iff₀ ha).mp (lt_of_not_ge hsmall)
    have hm := mul_lt_mul_of_pos_right hlarge hx'
    have hs : x^2 ≤ 2*c/a := (le_div_iff₀ ha).mpr (by nlinarith only [h,hm])
    have hs' : x ≤ Real.sqrt (2*c/a) := (Real.le_sqrt hx (by positivity)).mpr hs
    exact hs'.trans (le_add_of_nonneg_left (by positivity))

/-- Fixed far-endpoint high score bound, in the exact finite
antidiagonal geometry. This is the analytic endpoint bound underlying
the long-strip test in §13.1. -/
theorem conditionB_far_endpoint_probability {n : ℕ} (y : Fin (n+1))
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : LPP.ConditionB μ)
    (d η D K : ℝ) (hη : 0 ≤ η) (hD : 1 ≤ D) (hK : 1 < K)
    (hfar : let b := LPP.Landscape.intercept (simplex μ) d
      D*(timeWidth n (μ : Measure ℝᵒᵈ) b d K:ℝ) ≤ |(y.val:ℝ)-preferredPos n (μ : Measure ℝᵒᵈ) b d|) :
    let b := LPP.Landscape.intercept (simplex μ) d
    let A := timeScale n (μ : Measure ℝᵒᵈ) b d
    let C := Real.exp (1/2)*4*(23+|b|+|d|)
    (Measure.infinitePi (fun _ : Site n => (μ : Measure ℝᵒᵈ))).real (highEndpoint y b d (η*A)) ≤ 2*C*η/((K-1)*D)+Real.sqrt (2*C/((K-1)*D)) := by
  let hdual : IsProbabilityMeasure (μ : Measure ℝᵒᵈ) := inferInstanceAs (IsProbabilityMeasure μ)
  dsimp only at hfar ⊢
  let b := LPP.Landscape.intercept (simplex μ) d
  let A := timeScale n (μ : Measure ℝᵒᵈ) b d
  let C := Real.exp (1/2)*4*(23+|b|+|d|)
  let W := timeWidth n (μ : Measure ℝᵒᵈ) b d K
  let c := preferredPos n (μ : Measure ℝᵒᵈ) b d
  let μn : Measure (Site n → ℝᵒᵈ) := Measure.infinitePi (fun _ : Site n => (μ : Measure ℝᵒᵈ))
  let r := μn.real (highEndpoint y b d (η*A))
  have hμ' : ∀ᵐ w ∂(μ : Measure ℝᵒᵈ), 0 ≤ OrderDual.ofDual w ∧ OrderDual.ofDual w ≤ 1 := by
    change ∀ᵐ w ∂μ, w ∈ Icc (0:ℝ) 1
    rw [← hμ.support]
    exact Measure.support_mem_ae
  have hfree : freeMean n (μ : Measure ℝᵒᵈ) b d ≤ 0 := by
    have h := freeMean_nonpositive_stationary μ hμ (label μ d) (mean_lt_label hμ d) n
    rw [show label μ d-price μ (label μ d)=d from slope_label hμ d,price_label hμ d] at h
    exact h
  have hA : 0 < A := (by norm_num : (0:ℝ) < 1).trans_le (timeScale_ge_one n _ b d)
  have hW : 0 < W := @timeWidth_pos n (μ : Measure ℝᵒᵈ) hdual hμ' b d K hK.le
  have hW' : 0 < (W:ℝ) := Nat.cast_pos.mpr hW
  have hC : 0 < C := by unfold C; positivity
  have hD' : 0 < D := by linarith
  have hk' : 0 < K-1 := by linarith
  have hfar' : D*(W:ℝ) ≤ |(y.val:ℝ)-(c:ℝ)| := hfar
  have hcost : (K-1)*A*D ≤ costNat n (μ : Measure ℝᵒᵈ) b d y.val := by
    rcases le_total c y.val with h | h
    · have hval : (c:ℝ) ≤ y.val := by exact_mod_cast h
      rw [abs_of_nonneg (sub_nonneg.mpr hval)] at hfar'
      have hh : (W:ℝ) ≤ D*(W:ℝ) := by nlinarith only [mul_le_mul_of_nonneg_right hD hW'.le]
      have hh' : (c:ℝ)+(W:ℝ) ≤ y.val := by linarith
      have hy : c+W ≤ y.val := by exact_mod_cast hh'
      have hl := @right_cost_outside_band n y.val (Nat.le_of_lt_succ y.isLt) (μ : Measure ℝᵒᵈ)
        hdual hμ' b d K hK.le hfree hy
      change (K-1)*A*((y.val:ℝ)-c)/(W:ℝ) ≤ _ at hl
      refine le_trans ?_ hl
      apply (le_div_iff₀ hW').mpr
      have hmul := mul_le_mul_of_nonneg_left hfar' (by positivity : 0 ≤ (K-1)*A)
      nlinarith only [hmul]
    · have hval : (y.val:ℝ) ≤ c := by exact_mod_cast h
      rw [abs_of_nonpos (sub_nonpos.mpr hval)] at hfar'
      have hh : (W:ℝ) ≤ D*(W:ℝ) := by nlinarith only [mul_le_mul_of_nonneg_right hD hW'.le]
      have hh' : (y.val:ℝ)+(W:ℝ) ≤ c := by linarith
      have hy : y.val+W ≤ c := by exact_mod_cast hh'
      have hl := @left_cost_outside_band n y.val (Nat.le_of_lt_succ y.isLt) (μ : Measure ℝᵒᵈ)
        hdual hμ' b d K hK.le hfree hy
      change (K-1)*A*((c:ℝ)-y.val)/(W:ℝ) ≤ _ at hl
      refine le_trans ?_ hl
      apply (le_div_iff₀ hW').mpr
      have hfar'' : D*(W:ℝ) ≤ (c:ℝ)-y.val := by linarith
      have hmul := mul_le_mul_of_nonneg_left hfar'' (by positivity : 0 ≤ (K-1)*A)
      nlinarith only [hmul]
  have hr : 0 ≤ r := measureReal_nonneg
  change r ≤ _
  rcases eq_or_lt_of_le hr with hr0 | hrpos
  · rw [← hr0]
    positivity
  · have hgood : r ≤ μn.real (highEndpoint y b d (η*A)) := le_rfl
    have hmean := conditionB_endpointNegMean_from_good y μ hμ d (η*A) r
      (mul_nonneg hη hA.le) hrpos hgood
    dsimp only at hmean
    have hcn := @cost_le_negativeMean n y (μ : Measure ℝᵒᵈ) hdual hμ' b d
    have hb : (K-1)*A*D ≤ C*(η*A/r+A/r^2) := by
      have hh := hcost.trans (hcn.trans hmean)
      change (K-1)*A*D ≤ Real.exp (1/2)*(4*(23+|b|+|d|)*(η*A/r+A/r^2)) at hh
      unfold C
      linarith only [hh]
    have hmul := mul_le_mul_of_nonneg_right hb (sq_nonneg r)
    have he : C*(η*A/r+A/r^2)*r^2 = A*(C*η*r+C) := by field_simp <;> ring
    rw [he] at hmul
    have hquad : ((K-1)*D)*r^2 ≤ (C*η)*r+C := by
      apply le_of_mul_le_mul_left ?_ hA
      nlinarith only [hmul]
    change r ≤ 2*C*η/((K-1)*D)+Real.sqrt (2*C/((K-1)*D))
    rw [show 2*C*η = 2*(C*η) by ring]
    exact quadratic_probability_bound r ((K-1)*D) (C*η) C hr (by positivity)
      (by positivity) hC.le hquad

#print axioms conditionB_far_endpoint_probability
end KpzJumpAudit.FiniteLPP
