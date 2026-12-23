import JumpFreeCovSum
import JumpCompactFreeSecondMoment
import JumpFreeTubeBoundShared

noncomputable section
open MeasureTheory Set LPP.Shape
open scoped ENNReal
namespace KpzJumpAudit.FiniteLPP

/-- The first covariance lower bound of §14 for the true fixed Uniform law,
using the width W_T defined at a fixed slope. -/
theorem uniform_time_le_width_scale_sq_bounded (D : ℝ) (hD : 0≤D) (r : ℕ) (hr : 10≤r)
    (hshared : ∀ d : ℝ,|LPP.Landscape.intercept (simplex LPP.uniformWeights) d|+|d|≤D → SharedStripBound LPP.uniformWeights d r) :
    ∃ C : ℝ,0<C ∧ ∀ d : ℝ,|LPP.Landscape.intercept (simplex LPP.uniformWeights) d|+|d|≤D → ∀ n : ℕ,
      let μ : Measure ℝᵒᵈ := LPP.uniformWeights
      let b := LPP.Landscape.intercept (simplex LPP.uniformWeights) d
      let K := (r:ℝ)^4
      let A := timeScale n μ b d
      let W := timeWidth n μ b d K
      (n:ℝ)≤C*(W:ℝ)*A^2 := by
  let μ : Measure ℝᵒᵈ := LPP.uniformWeights
  letI hdual : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure LPP.uniformWeights)
  let K := (r:ℝ)^4
  let κ := (r:ℝ)^5/(16*(8*(r:ℝ)^2+1))
  let rate := Real.log 100/(3*(r:ℝ)^5)
  obtain ⟨c₀,c,hc₀,hc,hraw⟩ := finiteRawBad_bound LPP.uniformWeights LPP.uniform_conditionB
  have hr0 : (0:ℝ)<r := by exact_mod_cast (show 0<r by omega)
  have hκ : 0<κ := by unfold κ;positivity
  have hrate : 0<rate := by unfold rate;positivity
  obtain ⟨C₀,hC₀,hsecond⟩ := conditionB_freeScore_second_moment_bounded LPP.uniformWeights LPP.uniform_conditionB D hD r hr hshared
  let z := max 2 (Real.log 2400/rate)
  have hz : 2≤z := le_max_left _ _
  have hzp : 0<z := by linarith
  have hstripSmall : 300*Real.exp (-rate*z)≤1/8 := by
    have H : Real.log 2400≤rate*z := by
      have H' := (div_le_iff₀ (show 0<rate from hrate)).mp (le_max_right (2:ℝ) (Real.log 2400/rate))
      exact H'.trans_eq (mul_comm z rate)
    have h : Real.exp (-rate*z)≤Real.exp (-Real.log 2400) := by
      rw [Real.exp_le_exp,neg_mul]
      exact neg_le_neg H
    have e : Real.exp (-Real.log 2400)=1/2400 := by rw [Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ)<2400),one_div]
    rw [e] at h
    linarith only [h]
  obtain ⟨N,hN⟩ := exists_nat_ge (max 1 (max (2/c₀) (Real.log 8/c)))
  let q := (c₀/2)^3/64
  let C₁ := 4*z/κ+4
  have hq : 0<q := by unfold q; positivity
  have hC₁ : 0<C₁ := by unfold C₁; positivity
  let C := (N:ℝ)+1+C₀*C₁/q^2
  have hC : 0<C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro d hd' n
  let b := LPP.Landscape.intercept (simplex LPP.uniformWeights) d
  obtain ⟨_,_,hstrip⟩ := conditionB_freePathExcess_shared LPP.uniformWeights LPP.uniform_conditionB d r (hshared d hd')
  specialize hsecond d hd'
  dsimp only
  let A := timeScale n μ b d
  let W := timeWidth n μ b d K
  let P := Measure.infinitePi fun _ : Site n => μ
  have hA : 1≤A := timeScale_ge_one n μ b d
  have hK : 1≤K := one_le_pow₀ (by exact_mod_cast (show 1≤r by omega))
  have hW : 1≤W := @timeWidth_pos n μ hdual uniform_unit_ae b d K hK
  have hWr : (1:ℝ)≤W := by exact_mod_cast hW
  have hAw : 1≤(W:ℝ)*A^2 := by
    have H := mul_le_mul hWr (one_le_pow₀ hA : 1≤A^2) (by norm_num : (0:ℝ)≤1) (by positivity : 0≤(W:ℝ))
    simpa using H
  change (n:ℝ)≤C*(W:ℝ)*A^2
  by_cases hsmall : n≤N
  · have hN' : (n:ℝ)≤N := by exact_mod_cast hsmall
    have hNC : (N:ℝ)≤C := by
      have H : 0≤C₀*C₁/q^2 := by positivity
      unfold C
      linarith only [H]
    exact hN'.trans (hNC.trans (by simpa only [mul_one,←mul_assoc] using mul_le_mul_of_nonneg_left hAw hC.le))
  have hn : 0<n := by omega
  have hNn : (N:ℝ)≤n := by exact_mod_cast (Nat.le_of_lt (lt_of_not_ge hsmall))
  have hn0 : 1≤c₀/2*(n:ℝ) := by
    have H := ((le_max_left (2/c₀) (Real.log 8/c)).trans (le_max_right (1:ℝ) _)).trans (hN.trans hNn)
    have h := (div_le_iff₀ hc₀).mp H
    nlinarith only [h]
  have hn1 : Real.log 8≤c*(n:ℝ) := by
    have H := ((le_max_right (2/c₀) (Real.log 8/c)).trans (le_max_right (1:ℝ) _)).trans (hN.trans hNn)
    have h := (div_le_iff₀ hc).mp H
    linarith only [h]
  have hrawSmall : P.real (finiteRawBad n c₀)≤1/8 := by
    refine (hraw n hn).trans ?_
    have h : Real.exp (-c*n)≤Real.exp (-Real.log 8) := by
      rw [Real.exp_le_exp,neg_mul]
      exact neg_le_neg hn1
    have e : Real.exp (-Real.log 8)=1/8 := by rw [Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ)<8),one_div]
    rwa [e] at h
  let y := preferredY n μ b d
  have hy : endpointNegMean n y μ b d≤A := by
    change endpointNegMean n (preferredY n μ b d) μ b d≤A
    rw [preferredY_spec]
    linarith only [preferred_le_timeScale_sub n n le_rfl μ b d]
  have hApos : 0<A := by linarith
  have hp := @preferred_half_of_mean n y μ hdual uniform_unit_ae b d A hApos hy
  have hp' : (1/2:ℝ)≤P.real {ω | -(2*A)≤freeScore n ω b d} := by
    refine hp.trans (measureReal_mono (μ := P) ?_)
    intro ω hω
    exact (show -(2*A)≤endpointScore y ω b d from hω).trans (freeScore_ge_endpoint y ω b d)
  let v := (preferredPos n μ b d:ℝ)/n
  let B := tubeSites n v (2*z*(W:ℝ)/κ)
  have hcov := uniform_free_tube_covariance n b d K κ z c₀ hκ hz hc₀.le hn0 (show 0<timeWidth n μ b d K from lt_of_lt_of_le Nat.zero_lt_one hW) hp' hrawSmall
    ((hstrip n hn z (by linarith)).trans hstripSmall)
  have hcov' : q*n ≤ ∫ ω,freeScore n ω b d*(∑ v ∈ B,uniformCentered (ω v)) ∂P := by
    convert hcov using 1
    unfold q
    ring
  have hcorr := tube_correlation_lower_bound μ uniformCentered uniformCentered_measurable uniformCentered_bound
    uniformCentered_mean B (fun ω => freeScore n ω b d) (uniform_free_memLp n b d) (q*n) (by positivity) hcov'
  have hcard := tubeSites_card n v (2*z*(W:ℝ)/κ) (by positivity)
  have hcard' : (B.card:ℝ)≤(n:ℝ)*C₁*W := by
    apply hcard.trans
    have H := mul_le_mul_of_nonneg_right hWr (show 0≤4*(n:ℝ) by positivity)
    unfold C₁
    ring_nf at H ⊢
    linarith only [H]
  have hmoment : (∫ ω,(freeScore n ω b d)^2 ∂P)≤C₀*A^2 := hsecond n hn
  have hsq : (q*n)^2≤(C₀*A^2)*((n:ℝ)*C₁*W) :=
    hcorr.trans (mul_le_mul hmoment hcard' (by positivity) (by positivity))
  have hnn : (0:ℝ)<n := by exact_mod_cast hn
  have hmain : (q^2*(n:ℝ))≤C₀*C₁*(W:ℝ)*A^2 := by
    apply le_of_mul_le_mul_right _ hnn
    nlinarith only [hsq]
  have hh : (n:ℝ)≤(C₀*C₁/q^2)*W*A^2 := by
    have H := (le_div_iff₀ (sq_pos_of_pos hq)).mpr (show (n:ℝ)*q^2≤C₀*C₁*(W:ℝ)*A^2 by simpa only [mul_comm (n:ℝ) (q^2)] using hmain)
    convert H using 1
    ring
  refine hh.trans ?_
  have hcoef : C₀*C₁/q^2≤C := by unfold C; linarith
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef (by positivity)) (sq_nonneg A)

#print axioms uniform_time_le_width_scale_sq_bounded
end KpzJumpAudit.FiniteLPP
