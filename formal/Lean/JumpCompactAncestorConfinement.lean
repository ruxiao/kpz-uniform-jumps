import JumpAncestorWindowProb
import JumpUniformFullLossBoth
import JumpTerminalProbShared
import JumpCompactOutputTail
import JumpCompactInputBarrier
import JumpCompactBarrier
import JumpCompactStationaryPreferred
import JumpUniformCompactAllLossStrip

set_option maxHeartbeats 1500000

noncomputable section
open Classical MeasureTheory Set Real LPP.Stationary LPP.Directional LPP.Shape LPP.Landscape
namespace KpzJumpAudit.FiniteLPP

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Actual fixed-Uniform version of the simultaneous confinement bound
(17.1), on the product of the auxiliary recovering state and an
independent initial input satisfying (11.1). The state marginal on
the future array is the actual iid Uniform product law. -/
theorem uniform_ancestor_confinement_compact (a e : ℝ) (hae : a≤e) (r : ℕ) (hr : 10≤r)
    (HS : ∀ d∈Icc a e,SharedStripBound LPP.uniformWeights d r)
    (Cw : ℝ) (hCw : 0<Cw)
    (HW : ∀ d∈Icc a e,∀ T : ℕ,0<T→
      let μ := LPP.uniformWeights
      let b := intercept (simplex μ) d
      (timeWidth T (μ:Measure ℝᵒᵈ) b d ((r:ℝ)^4):ℝ)≤Cw*(timeScale T (μ:Measure ℝᵒᵈ) b d)^2)
    (B : ℝ) (hB : 0<B) :
    ∃ (γ C : ℝ),0<γ ∧ 0<C ∧ ∀ d∈Icc a e,∀ (ρ : Measure Ω) [IsProbabilityMeasure ρ] (X : ℤ→Ω→ℝ),
    (∀ r : ℝ,1≤r→∀ (i : ℤ) (k : ℕ),0<k →
      eLpNorm (X (i+k)-X i) (ENNReal.ofReal r) ρ≤ENNReal.ofReal (B*r*√(k:ℝ))) →
      ∃ ν : ProbabilityMeasure State,
      RecoveringLaw (iidLaw LPP.uniformWeights) ν ∧
      let μ := LPP.uniformWeights
      let b := intercept (simplex μ) d
      let K := (r:ℝ)^4
      let κ := (r:ℝ)^5/(16*(8*(r:ℝ)^2+1))
      ∀ (N T i : ℕ) (hT : 0<T) (hTN : T≤N)
        (hpad : i+preferredPos T (μ:Measure ℝᵒᵈ) b d+timeWidth T (μ:Measure ℝᵒᵈ) b d K+T≤N),
        T≤ i →
        (let W := timeWidth T (μ:Measure ℝᵒᵈ) b d K
         let x1 := (N:ℝ)-preferredPos T (μ:Measure ℝᵒᵈ) b d-(i+W)
         8*(r:ℝ)^2*W+2*W+2*T≤ x1 ∧ x1+W≤(N:ℝ)-3*T-16*(r:ℝ)^2*W) →
      ∀ z : ℝ,1≤z →
        ((ν:Measure State).prod ρ).real {s | ¬ancestorWindowBound hTN (μ:Measure ℝᵒᵈ) b d K κ z hpad
          (fromStationary N s.1) (fun x=>X x s.2-X i s.2)}≤C*exp (-γ*√z) := by
  let μ := LPP.uniformWeights
  let hμ := LPP.uniform_conditionB
  let K := (r:ℝ)^4
  let κ := (r:ℝ)^5/(16*(8*(r:ℝ)^2+1))
  let rate := Real.log 100/(3*(r:ℝ)^5)
  have hr0 : (0:ℝ)<r := by exact_mod_cast (show 0<r by omega)
  have hκ : 0<κ := by unfold κ;positivity
  have hrate : 0<rate := by unfold rate;positivity
  let D := √Cw
  have hD : 0<D := sqrt_pos.mpr hCw
  obtain ⟨S,S',hS,hS',Hbounds⟩ := compact_slope_plane_bounds μ hμ a e
  obtain ⟨Bs,hBs,Hfield⟩ := directional_field (p₁:=label μ S) hμ (mean_lt_label hμ (-S))
    ((strictMono_label hμ).monotone (by linarith))
  obtain ⟨cY,CY,hcY,hCY,HY⟩ := directional_barrier_uniform Bs D (κ/4) hBs hD (by positivity)
  obtain ⟨cO,hcO,HO⟩ := stationary_output_osc_tail_uniform Bs D hBs hD
  obtain ⟨cG,CG,hcG,hCG,HG⟩ := general_input_barrier_uniform (Ω:=Ω) B D (κ/4) hB hD (by positivity)
  obtain ⟨cH,hcH,HH⟩ := stationary_preferred_lower_bounded μ hμ S hS
  let γ := min rate (min cY (min cH (min cO cG)))
  let C := 300*exp (2*rate)+CY+exp (1/2)+exp 1+CG
  have hγ : 0<γ := lt_min hrate (lt_min hcY (lt_min hcH (lt_min hcO hcG)))
  refine ⟨γ,C,hγ,by unfold C;positivity,?_⟩
  intro d hd' ρ hρ X hX
  let b := intercept (simplex μ) d
  let p := label μ d
  have hp : p-b=d := by unfold p b; rw [←price_label hμ d];exact slope_label hμ d
  have hb : price μ p=b := price_label hμ d
  have hs := HS d hd'
  obtain ⟨_,_,_,hterm⟩ := hs.2
  have hdBound := (Hbounds d hd').1
  have hdabs : |d|≤S := by linarith only [hdBound,abs_nonneg b]
  have hdI : d∈Icc (-S) S := abs_le.mp hdabs
  have hpI : p∈Icc (label μ (-S)) (label μ S) :=
    ⟨(strictMono_label hμ).monotone hdI.1,(strictMono_label hμ).monotone hdI.2⟩
  obtain ⟨ν,field,hν,hh,hi,he,hstat,hcontact,hrep,hmax⟩ := Hfield p hpI
  have hmax' (x : LPP.Site) (r : ℝ) (hr : 1≤r) (k : ℕ) :
      eLpNorm (centeredMax p b x (1,-1) k) (ENNReal.ofReal r) (ν:Measure State)≤
        ENNReal.ofReal (Bs*r*√(k:ℝ)) := by
    rw [←hb]
    exact hmax x (1,-1) (Or.inr (Or.inr rfl)) r hr k
  refine ⟨ν,hν,?_⟩
  dsimp only
  intro N T i hT hTN hpad hi hpadr z hz
  let A := timeScale T (μ:Measure ℝᵒᵈ) b d
  let W := timeWidth T (μ:Measure ℝᵒᵈ) b d K
  let c := preferredPos T (μ:Measure ℝᵒᵈ) b d
  have hμ0 : ∀ᵐ w ∂(μ:Measure ℝᵒᵈ),0≤OrderDual.ofDual w ∧ OrderDual.ofDual w≤1 := by
    change ∀ᵐ w ∂μ,w∈Icc (0:ℝ) 1
    rw [←LPP.uniform_conditionB.support];exact Measure.support_mem_ae
  letI hd : IsProbabilityMeasure (μ:Measure ℝᵒᵈ) := inferInstanceAs (IsProbabilityMeasure μ)
  have hK : 1≤K := one_le_pow₀ (by exact_mod_cast (show 1≤r by have := hs.1;omega))
  have hW : 0<W := @timeWidth_pos T (μ:Measure ℝᵒᵈ) hd hμ0 b d K hK
  have hA : 0<A := (by norm_num : (0:ℝ)<1).trans_le (timeScale_ge_one T _ b d)
  have hWA : √(W:ℝ)≤D*A := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    have H := HW d hd' T hT
    change (W:ℝ)≤Cw*A^2 at H
    unfold D
    rw [mul_pow,Real.sq_sqrt hCw.le]
    exact H
  have hpad' : i+c+W+T≤N := hpad
  have hi' : T≤ i+c := by omega
  have hP := ancestor_window_product_bound hT hTN (μ:Measure ℝᵒᵈ) p b K κ z hκ hz
    (by rw [hp];exact hW) (by rw [hp];exact hi') (by rw [hp];exact hpad') ν ρ X hν.localRule
  simp only [hp] at hP
  let E : Set State := {s | fromStationary N s∈normalizedTerminalStrip N T (μ:Measure ℝᵒᵈ) b d K κ i z}
  let F := directionalBarrierEvent p b (reflectedAt 0 i) (1,-1) W A (κ/4) z
  let H := ancestorPreferredBad N T i (μ:Measure ℝᵒᵈ) b d z hTN (by omega)
  let O : Set State := {s | z*A < centeredMax p b (reflectedAt T (i+c)) (1,-1) W s}
  let G := generalInputBarrier X i W A (κ/4) z
  have hE : (ν:Measure State).real E≤300*exp (2*rate)*exp (-rate*z) := by
    unfold E
    rw [terminalStrip_on_stationary N T μ hν]
    apply hterm N T hT hTN i z hz (by exact_mod_cast hi)
    have hvT : (c:ℝ)/T*T=c := by field_simp
    change 8*(r:ℝ)^2*W+2*W+2*T≤N-(c:ℝ)/T*T-(i+W) ∧
      N-(c:ℝ)/T*T-(i+W)+W≤(N:ℝ)-3*T-16*(r:ℝ)^2*W
    rw [hvT]
    exact hpadr
  have hF := HY ν p b (1,-1) hmax' (reflectedAt 0 i) W A z hW hWA hz
  have hO := HO ν p b hmax' (reflectedAt T (i+c)) W A z hW hWA hz
  have hG := HG ρ X hX i W A z hW hWA hz
  have hH : (ν:Measure State).real H≤exp (1/2)*exp (-cH*z) := by
    have H₁ := HH d hdBound hν N T 0 T (i+c) (by omega) hi' (by omega) le_rfl z (by linarith)
    let a := Seg.make N 0 i T c (by omega) (by omega) (preferredPos_le T _ b d)
    let a' := terminalSeg N 0 T (i+c) (by omega) hi' (by omega) (preferredY T (μ:Measure ℝᵒᵈ) b d)
    have he : a'=a := Seg.ext_coords rfl (by change i+c-c=i;omega) rfl rfl
    change (ν:Measure State).real {s | Seg.score a' (fromStationary N s) b d≤-z*A}≤_ at H₁
    rw [he] at H₁
    exact H₁
  have hsqrt : √z≤z := Real.sqrt_le_iff.mpr ⟨by linarith,by nlinarith only [mul_nonneg (show 0≤z by linarith) (show 0≤z-1 by linarith)]⟩
  have hExp (a : ℝ) (ha : γ≤a) : exp (-a*√z)≤exp (-γ*√z) := by
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_right ha (sqrt_nonneg z)
    linarith
  have hExp' (a : ℝ) (ha : γ≤a) : exp (-a*z)≤exp (-γ*√z) := by
    apply (Real.exp_le_exp.mpr ?_).trans (hExp a ha)
    have h := mul_le_mul_of_nonneg_left hsqrt (hγ.le.trans ha)
    linarith
  have hrγ : γ≤rate := min_le_left _ _
  have hYγ : γ≤cY := (min_le_right _ _).trans (min_le_left _ _)
  have hHγ : γ≤cH := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hOγ : γ≤cO := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hGγ : γ≤cG := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have h1 := hE.trans (mul_le_mul_of_nonneg_left (hExp' rate hrγ) (by positivity : 0≤300*exp (2*rate)))
  have h2 := hF.trans (mul_le_mul_of_nonneg_left (hExp cY hYγ) hCY.le)
  have h3 := hH.trans (mul_le_mul_of_nonneg_left (hExp' cH hHγ) (exp_pos _).le)
  have h4 := hO.trans (mul_le_mul_of_nonneg_left (hExp cO hOγ) (exp_pos _).le)
  have h5 := hG.trans (mul_le_mul_of_nonneg_left (hExp cG hGγ) hCG.le)
  refine hP.trans ?_
  change (ν:Measure State).real E+(ν:Measure State).real F+(ν:Measure State).real H+
      (ν:Measure State).real O+ρ.real G≤C*exp (-γ*√z)
  unfold C
  nlinarith only [h1,h2,h3,h4,h5]

#print axioms uniform_ancestor_confinement_compact
end KpzJumpAudit.FiniteLPP
