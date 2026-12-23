import JumpShapeCompare
import JumpCompactLongMoment

noncomputable section
set_option maxHeartbeats 2000000
open MeasureTheory Set Filter Topology LPP.Shape
namespace KpzJumpAudit.FiniteLPP

theorem conditionB_shape_comparison_first_uniform (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : LPP.ConditionB μ) (S : Set ℝ) (r : ℕ) (hr : 10≤r)
    (hshared : ∀ d∈S,SharedStripBound μ d r) :
    ∃ θ δ C : ℝ,0<θ ∧ 0<δ ∧ 1≤C ∧ ∀ d∈S,
      let b := LPP.Landscape.intercept (simplex μ) d
      let K := (r:ℝ)^4
      ∀ T : ℕ,0<T → ∀ x∈Icc (0:ℝ) 1,
        let A := timeScale T (μ : Measure ℝᵒᵈ) b d
        let W := (timeWidth T (μ : Measure ℝᵒᵈ) b d K:ℝ)
        let c := (preferredPos T (μ : Measure ℝᵒᵈ) b d:ℝ)
        |T*x-c|≤W/δ*(Real.log C+θ*T*(b+d*x-simplex μ x)/A) := by
  letI hd : IsProbabilityMeasure (μ : Measure ℝᵒᵈ) := inferInstanceAs (IsProbabilityMeasure μ)
  obtain ⟨θ,δ,C,hθ,hδ,hC,hmoment⟩ := conditionB_longEndpoint_moment_uniform μ hμ S r hr hshared
  refine ⟨θ,δ,C,hθ,hδ,hC,?_⟩
  intro d hdS
  specialize hmoment d hdS
  dsimp only
  intro T hT x hx
  let b := LPP.Landscape.intercept (simplex μ) d
  let K := (r:ℝ)^4
  let A := timeScale T (μ : Measure ℝᵒᵈ) b d
  let W := (timeWidth T (μ : Measure ℝᵒᵈ) b d K:ℝ)
  let c := (preferredPos T (μ : Measure ℝᵒᵈ) b d:ℝ)
  let y := approximatingEndpoint T x hx
  let ψ := b+d*x-simplex μ x
  let mean (m : ℕ) := endpointMean (m*T) (y m) (μ : Measure ℝᵒᵈ) b d/(m:ℝ)
  let disp (m : ℕ) := abs ((⌊(((y m).val:ℝ)-(m:ℝ)*c)/W⌋:ℤ):ℝ)/(m:ℝ)
  have hμ' : ∀ᵐ w ∂(μ : Measure ℝᵒᵈ),0≤OrderDual.ofDual w ∧ OrderDual.ofDual w≤1 := by
    change ∀ᵐ w ∂μ,w∈Icc (0:ℝ) 1
    rw [←hμ.support];exact Measure.support_mem_ae
  have hK : 1≤K := one_le_pow₀ (by exact_mod_cast (show 1≤r by omega))
  have hWn := @timeWidth_pos T (μ : Measure ℝᵒᵈ) hd hμ' b d K hK
  have hW : 0<W := by unfold W;exact_mod_cast (show 0<timeWidth T (μ : Measure ℝᵒᵈ) b d K by omega)
  have hA : 0<A := (by norm_num : (0:ℝ)<1).trans_le (timeScale_ge_one T _ b d)
  have ht : (0:ℝ)<T := by exact_mod_cast hT
  have hmean : Tendsto mean atTop (𝓝 (-T*ψ)) := by
    have H := endpointMean_scaled_limit μ hμ T hT x b d hx y (approximatingEndpoint_tendsto T hT x hx)
    have he : (T:ℝ)*(simplex μ x-b-d*x)= -T*ψ := by unfold ψ;ring
    rwa [he] at H
  have hdisp : Tendsto disp atTop (𝓝 (|T*x-c|/W)) := normalized_bin_abs_tendsto T hT W c x hW hx
  have hb (m : ℕ) : θ/A*mean m≤Real.log C-δ*disp m := by
    by_cases hm : m=0
    · subst m; simp [mean,disp,Real.log_nonneg hC]
    have hm' : 0<(m:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm
    have hE := hmoment T hT m (y m)
    let V := Measure.infinitePi (fun _ : Site (m*T) => (μ : Measure ℝᵒᵈ))
    let X := fun ω : Site (m*T) → ℝᵒᵈ => endpointScore (y m) ω b d
    let D := abs ((⌊(((y m).val:ℝ)-(m:ℝ)*c)/W⌋:ℤ):ℝ)
    have hE' : (∫ ω,Real.exp (θ*(X ω/A)) ∂V)≤C^m*Real.exp (-δ*D) := by
      simpa only [decay,Int.cast_zero,sub_zero,D] using hE
    have hiX : Integrable X V := @endpoint_integrable (m*T) (y m) (μ : Measure ℝᵒᵈ) hd hμ' b d
    have hex : (fun ω => Real.exp (θ*X ω/A))=(fun ω => Real.exp (θ*(X ω/A))) := by
      funext ω;congr 1;ring
    have hiExp : Integrable (fun ω => Real.exp (θ*X ω/A)) V := by
      rw [hex]
      exact @endpoint_exp_integrable (m*T) (y m) (μ : Measure ℝᵒᵈ) hd hμ' b d θ A hθ.le hA
    have hV : IsProbabilityMeasure V := by unfold V; infer_instance
    have H : (∫ ω,Real.exp (θ*X ω/A) ∂V)≤C^m*Real.exp (-δ*D) := by
      change (∫ ω,(fun ω => Real.exp (θ*X ω/A)) ω ∂V)≤_
      rw [hex]
      exact hE'
    have h := @mean_bound_from_moment _ _ V hV X θ A C δ D m hθ hA (by linarith) hiX hiExp H
    have hdiv := div_le_div_of_nonneg_right h hm'.le
    change θ/A*(endpointMean (m*T) (y m) (μ : Measure ℝᵒᵈ) b d)/(m:ℝ)≤_ at hdiv
    unfold mean disp
    change θ/A*(endpointMean (m*T) (y m) (μ : Measure ℝᵒᵈ) b d/(m:ℝ))≤Real.log C-δ*(D/(m:ℝ))
    calc
      _ = θ/A*endpointMean (m*T) (y m) (μ : Measure ℝᵒᵈ) b d/(m:ℝ) := by ring
      _ ≤ _ := hdiv.trans_eq (by field_simp)
  have hψ : 0≤ψ := by
    unfold ψ b
    have H := (intercept_max hμ d).2 (show simplex μ x-d*x∈(fun u => simplex μ u-d*u) '' Icc 0 1 from ⟨x,hx,rfl⟩)
    linarith
  exact shape_from_normalized_means θ A C δ W T x c ψ hθ hA hC hδ hW ht hψ mean disp hmean hdisp hb

#print axioms conditionB_shape_comparison_first_uniform
end KpzJumpAudit.FiniteLPP
