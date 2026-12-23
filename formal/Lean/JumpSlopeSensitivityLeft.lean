import JumpSlopeActualGeometryLeft
import JumpSlopeLossTransfer

noncomputable section
open Classical MeasureTheory Set Real LPP.Shape LPP.Landscape
namespace KpzJumpAudit.FiniteLPP

/-- Quantitative one-sided form of §17.2 at actual fixed-law scales.
Only the stated *uniform* reverse-variance/shape upper constants and
common-loss probability enter. The lemma does not infer uniformity
from pointwise existence. -/
theorem actual_slope_sensitivity_left (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : LPP.ConditionB μ)
    (d x : ℝ) (hx : x∈Ioo (0:ℝ) 1) (hdir : d<deriv (simplex μ) x)
    (T r : ℕ) (hT : 0<T) (hr : 10≤r) (C U p : ℝ) (hC : 0<C) (hU : 0<U) (hp : 0<p) (hp₁ : p≤1) :
    let e := (d+deriv (simplex μ) x)/2
    let b := intercept (simplex μ) d
    let b' := intercept (simplex μ) e
    let K := (r:ℝ)^4
    let A := timeScale T (μ:Measure ℝᵒᵈ) b d
    let A' := timeScale T (μ:Measure ℝᵒᵈ) b' e
    let W := timeWidth T (μ:Measure ℝᵒᵈ) b d K
    let W' := timeWidth T (μ:Measure ℝᵒᵈ) b' e K
    shapeDeficit μ d x≤2*(A/T) →
    A'^2≤C*(W':ℝ) →
    (W':ℝ)≤U*T*deficitWidth μ e (A'/T) →
    (∃ N i : ℕ,T≤N ∧ i+T≤N ∧
      p≤(Measure.infinitePi (fun _ : Site N=>(μ:Measure ℝᵒᵈ))).real
        (segEvent N (middleWindowPred 0 T i W false) b d (-10*A))ᶜ) →
    (deriv (simplex μ) x-d)*A≤4*C*U*(1/(p/2)+6/(p/2)^2) := by
  dsimp only
  intro hlow hrev hshape hfull
  let e := (d+deriv (simplex μ) x)/2
  let δ := e-d
  let b := intercept (simplex μ) d
  let b' := intercept (simplex μ) e
  let K := (r:ℝ)^4
  let A := timeScale T (μ:Measure ℝᵒᵈ) b d
  let A' := timeScale T (μ:Measure ℝᵒᵈ) b' e
  let W := timeWidth T (μ:Measure ℝᵒᵈ) b d K
  let W' := timeWidth T (μ:Measure ℝᵒᵈ) b' e K
  let ε := p/2
  have hε : 0<ε := by unfold ε;positivity
  have hε1 : ε≤1 := by unfold ε;linarith
  have hδ : 0<δ := by unfold δ e;linarith
  have hδeq : 2*δ=deriv (simplex μ) x-d := by unfold δ e;ring
  have hA : 0<A := (by norm_num : (0:ℝ)<1).trans_le (timeScale_ge_one T _ b d)
  have hA' : 0<A' := (by norm_num : (0:ℝ)<1).trans_le (timeScale_ge_one T _ b' e)
  have hTr : 0<(T:ℝ) := by exact_mod_cast hT
  obtain ⟨z,hz,hzero,hzx,hgeo,Hgeo⟩ := actual_slope_mid_contact_left μ hμ d x (A/T) hx (by positivity) hdir hlow
  change shapeDeficit μ d z+δ*|x-z|≤2*(A/T) at hgeo
  have hwd : deficitWidth μ e (A'/T)≤2*(A'/T+6*(A/T))/δ := by
    apply deficitWidth_le μ hμ e (A'/T) _ (by positivity)
    intro x₁ h₁ x₂ h₂
    have H₁ := (Hgeo x₁ h₁.1).trans h₁.2
    have H₂ := (Hgeo x₂ h₂.1).trans h₂.2
    change δ*|x₁-z|-6*(A/T)≤A'/T at H₁
    change δ*|x₂-z|-6*(A/T)≤A'/T at H₂
    have H := abs_add_le (x₁-z) (z-x₂)
    rw [show x₁-z+(z-x₂)=x₁-x₂ by ring,abs_sub_comm z x₂] at H
    apply (le_div_iff₀ hδ).2
    have H' := mul_le_mul_of_nonneg_left H hδ.le
    rw [mul_add] at H'
    linarith only [H',H₁,H₂]
  change (W':ℝ)≤U*T*deficitWidth μ e (A'/T) at hshape
  change A'^2≤C*(W':ℝ) at hrev
  have hw' : (W':ℝ)≤2*U*(A'+6*A)/δ := by
    have H := hshape.trans (mul_le_mul_of_nonneg_left hwd (by positivity : 0≤U*T))
    convert H using 1 <;> field_simp <;> ring
  have hratio : δ*A'^2≤2*C*U*(A'+6*A) := by
    have H := hrev.trans (mul_le_mul_of_nonneg_left hw' hC.le)
    have H' := (le_div_iff₀ hδ).mp (show A'^2≤2*C*U*(A'+6*A)/δ by convert H using 1 <;> ring)
    simpa [mul_comm] using H'
  by_contra! hlarge
  have hlarge' : 2*C*U*(1/ε+6/ε^2)<δ*A := by
    rw [←hδeq] at hlarge
    unfold ε
    linarith
  have hAsmall : A'≤ε*A := by
    by_contra! hh
    let q := A'/A
    have hq : ε<q := (lt_div_iff₀ hA).2 hh
    have hq0 : 0<q := hε.trans hq
    have hqA : q*A=A' := by unfold q;field_simp
    have h1 : δ*A≤2*C*U*(1/q+6/q^2) := by
      rw [←hqA] at hratio
      have h' := (mul_le_mul_iff_left₀ hA).mp (show (δ*A*q^2)*A≤(2*C*U*(q+6))*A by nlinarith only [hratio])
      have h'' := (le_div_iff₀ (sq_pos_of_pos hq0)).2 h'
      convert h'' using 1
      field_simp
      <;> ring
    have hi : 1/q≤1/ε := div_le_div_of_nonneg_left (by norm_num) hε hq.le
    have hi2 : 6/q^2≤6/ε^2 := div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hε)
      (pow_le_pow_left₀ hε.le hq.le 2)
    exact (not_le_of_gt hlarge') (h1.trans (mul_le_mul_of_nonneg_left (add_le_add hi hi2) (by positivity)))
  let y := preferredY T (μ:Measure ℝᵒᵈ) b' e
  obtain ⟨hdef,hmean⟩ := preferred_deficit_at_scale μ hμ e T hT
  change (T:ℝ)*shapeDeficit μ e (y.val/(T:ℝ))≤A' at hdef
  change endpointNegMean T y (μ:Measure ℝᵒᵈ) b' e≤A' at hmean
  have hy : y.val/(T:ℝ)∈Icc (0:ℝ) 1 :=
    ⟨by positivity,(div_le_one hTr).2 (by exact_mod_cast (Nat.le_of_lt_succ y.isLt))⟩
  have hygeo := Hgeo (y.val/(T:ℝ)) hy
  change δ*|y.val/(T:ℝ)-z|-6*(A/T)≤shapeDeficit μ e (y.val/(T:ℝ)) at hygeo
  have hshift : (T:ℝ)*δ*|y.val/(T:ℝ)-z|≤A'+6*A := by
    have H := mul_le_mul_of_nonneg_left hygeo hTr.le
    have heq : (T:ℝ)*(6*(A/T))=6*A := by field_simp
    rw [mul_sub,heq] at H
    linarith only [H,hdef]
  have hzlow : (T:ℝ)*shapeDeficit μ d z≤2*A := by
    have H := mul_le_mul_of_nonneg_left hgeo hTr.le
    have H' : 0≤δ*|x-z| := by positivity
    have H'' : (T:ℝ)*(2*(A/T))=2*A := by field_simp
    rw [H''] at H
    nlinarith only [H,H',hTr]
  have hplane : (b-b')*T+(d-e)*y.val≤A'+8*A := by
    have hzero' : shapeDeficit μ e z=0 := hzero
    have hb : b-b'=shapeDeficit μ d z+δ*z := by
      unfold shapeDeficit δ b b' at *
      linarith only [hzero']
    have hEq : (b-b')*T+(d-e)*y.val =
        (T:ℝ)*shapeDeficit μ d z+T*δ*(z-y.val/(T:ℝ)) := by
      rw [hb,show d-e=-δ by unfold δ;ring]
      field_simp
      ring
    rw [hEq]
    have H := mul_le_mul_of_nonneg_left (neg_le_abs (y.val/(T:ℝ)-z)) (show 0≤(T:ℝ)*δ by positivity)
    linarith only [hzlow,hshift,H]
  obtain ⟨N,i,hNT,hi,hP⟩ := hfull
  letI hd : IsProbabilityMeasure (μ:Measure ℝᵒᵈ) := inferInstanceAs (IsProbabilityMeasure μ)
  have hμ' : ∀ᵐ w ∂(μ:Measure ℝᵒᵈ),0≤OrderDual.ofDual w ∧ OrderDual.ofDual w≤1 := by
    change ∀ᵐ w ∂μ,w∈Icc (0:ℝ) 1
    rw [←hμ.support];exact Measure.support_mem_ae
  have hK : 1≤K := one_le_pow₀ (by exact_mod_cast (show 1≤r by omega))
  have hW : 0<W := @timeWidth_pos T (μ:Measure ℝᵒᵈ) hd hμ' b d K hK
  let P := Measure.infinitePi (fun _ : Site T=>(μ:Measure ℝᵒᵈ))
  have hprob := @start_loss_endpoint_probability (μ:Measure ℝᵒᵈ) hd N T i W hNT hi hW b d (-10*A) p hP y
  have hsub : {ω | endpointScore y ω b d < -10*A}⊆{ω | endpointScore y ω b' e < -A} := by
    intro ω hω
    have H := endpointScore_tilt y ω b d b' e
    have hh := mul_le_mul_of_nonneg_right hε1 hA.le
    change endpointScore y ω b d < -10*A at hω
    change endpointScore y ω b' e < -A
    linarith only [H,hplane,hω,hAsmall,hh]
  have hmark := @preferred_endpoint_loss_upper (μ:Measure ℝᵒᵈ) hd hμ' T b' e A hA
  have hfin := hprob.trans ((measureReal_mono (μ:=P) hsub).trans hmark)
  change p≤endpointNegMean T y (μ:Measure ℝᵒᵈ) b' e/A at hfin
  have H := (le_div_iff₀ hA).mp hfin
  unfold ε at hAsmall
  nlinarith only [H,hmean,hAsmall,mul_pos hp hA]

#print axioms actual_slope_sensitivity_left
end KpzJumpAudit.FiniteLPP
