import JumpLongMoment
import JumpShapeMeanLimit
import JumpShapeJensen

noncomputable section
set_option maxHeartbeats 2000000
open MeasureTheory Set Filter Topology LPP.Shape
namespace KpzJumpAudit.FiniteLPP

def approximatingEndpoint (T : ℕ) (x : ℝ) (hx : x∈Icc (0:ℝ) 1)
    (m : ℕ) : Fin (m*T+1) :=
  ⟨⌊((m*T:ℕ):ℝ)*x⌋₊,by
    have h : (((m*T:ℕ):ℝ)*x)≤((m*T:ℕ):ℝ) := by
      simpa using mul_le_mul_of_nonneg_left hx.2 (show 0≤((m*T:ℕ):ℝ) by positivity)
    exact Nat.lt_succ_of_le (Nat.floor_le_of_le h)⟩

theorem approximatingEndpoint_tendsto (T : ℕ) (hT : 0<T) (x : ℝ) (hx : x∈Icc (0:ℝ) 1) :
    Tendsto (fun m : ℕ => (approximatingEndpoint T x hx m).val/((m*T:ℕ):ℝ)) atTop (𝓝 x) := by
  let y (m : ℕ) := (approximatingEndpoint T x hx m).val/((m*T:ℕ):ℝ)
  have hmt : Tendsto (fun m : ℕ => m*T) atTop atTop :=
    tendsto_atTop_mono (fun m => Nat.le_mul_of_pos_right m hT) tendsto_id
  have hzero := (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).comp hmt
  have hlo : ∀ᶠ m : ℕ in atTop,x-1/((m*T:ℕ):ℝ)≤y m := by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
    have hpos : 0<((m*T:ℕ):ℝ) := by exact_mod_cast Nat.mul_pos hm hT
    have hf := Nat.lt_floor_add_one (((m*T:ℕ):ℝ)*x)
    change (((m*T:ℕ):ℝ)*x)<((approximatingEndpoint T x hx m).val:ℝ)+1 at hf
    apply (le_div_iff₀ hpos).mpr
    calc
      _ = x*((m*T:ℕ):ℝ)-1 := by field_simp
      _ ≤ _ := by nlinarith only [hf]
  have hhi : ∀ᶠ m : ℕ in atTop,y m≤x := by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
    have hpos : 0<((m*T:ℕ):ℝ) := by exact_mod_cast Nat.mul_pos hm hT
    apply (div_le_iff₀ hpos).mpr
    have hf := Nat.floor_le (mul_nonneg hpos.le hx.1)
    change ((approximatingEndpoint T x hx m).val:ℝ)≤((m*T:ℕ):ℝ)*x at hf
    nlinarith only [hf]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using tendsto_const_nhds.sub hzero) tendsto_const_nhds hlo hhi

theorem normalized_bin_abs_tendsto (T : ℕ) (hT : 0<T) (W c x : ℝ)
    (hW : 0<W) (hx : x∈Icc (0:ℝ) 1) :
    Tendsto (fun m : ℕ => abs ((⌊(((approximatingEndpoint T x hx m).val:ℝ)-(m:ℝ)*c)/W⌋:ℤ):ℝ)/(m:ℝ))
      atTop (𝓝 (|T*x-c|/W)) := by
  let y (m : ℕ) := (approximatingEndpoint T x hx m).val/((m*T:ℕ):ℝ)
  let F (m : ℕ) := (((approximatingEndpoint T x hx m).val:ℝ)-(m:ℝ)*c)/W
  let f (m : ℕ) := F m/(m:ℝ)
  let q (m : ℕ) := ((⌊F m⌋:ℤ):ℝ)/(m:ℝ)
  have hy := approximatingEndpoint_tendsto T hT x hx
  have hv : Tendsto (fun m => ((T:ℝ)*y m-c)/W) atTop (𝓝 ((T*x-c)/W)) :=
    ((tendsto_const_nhds.mul hy).sub tendsto_const_nhds).div_const _
  have hf : Tendsto f atTop (𝓝 ((T*x-c)/W)) := by
    apply hv.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
    unfold f F y
    push_cast
    have hm' : (m:ℝ)≠0 := by exact_mod_cast hm.ne'
    have hT' : (T:ℝ)≠0 := by exact_mod_cast hT.ne'
    field_simp
  have hzero := tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)
  have hlo : ∀ᶠ m : ℕ in atTop, f m-1/(m:ℝ)≤q m := by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
    have hmr : 0<(m:ℝ) := by exact_mod_cast hm
    unfold f q
    rw [←sub_div]
    exact div_le_div_of_nonneg_right (by linarith [Int.lt_floor_add_one (F m)]) hmr.le
  have hhi : ∀ᶠ m : ℕ in atTop,q m≤f m :=
    Filter.Eventually.of_forall fun m => div_le_div_of_nonneg_right (Int.floor_le (F m)) (by positivity)
  have hq : Tendsto q atTop (𝓝 ((T*x-c)/W)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hf.sub hzero) hf hlo hhi
  have h := continuous_abs.continuousAt.tendsto.comp hq
  rw [abs_div,abs_of_pos hW] at h
  apply h.congr'
  exact Filter.Eventually.of_forall fun m => by unfold q F; simp only [Function.comp_apply];rw [abs_div,abs_of_nonneg (by positivity : 0≤(m:ℝ))]

/-- First inequality of (13.2) for every real direction x in the closed
simplex, with explicit constants for the actual ConditionB law. -/
theorem conditionB_shape_comparison_first (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : LPP.ConditionB μ) (d : ℝ) :
    ∃ r : ℕ,10≤r ∧ ∃ θ δ C : ℝ,0<θ ∧ 0<δ ∧ 1≤C ∧
      let b := LPP.Landscape.intercept (simplex μ) d
      let K := (r:ℝ)^4
      ∀ T : ℕ,0<T → ∀ x∈Icc (0:ℝ) 1,
        let A := timeScale T (μ : Measure ℝᵒᵈ) b d
        let W := (timeWidth T (μ : Measure ℝᵒᵈ) b d K:ℝ)
        let c := (preferredPos T (μ : Measure ℝᵒᵈ) b d:ℝ)
        |T*x-c|≤W/δ*(Real.log C+θ*T*(b+d*x-simplex μ x)/A) := by
  letI hd : IsProbabilityMeasure (μ : Measure ℝᵒᵈ) := inferInstanceAs (IsProbabilityMeasure μ)
  obtain ⟨r,hr,θ,δ,C,hθ,hδ,hC,hmoment⟩ := conditionB_longEndpoint_moment μ hμ d
  refine ⟨r,hr,θ,δ,C,hθ,hδ,hC,?_⟩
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

#print axioms conditionB_shape_comparison_first
end KpzJumpAudit.FiniteLPP
