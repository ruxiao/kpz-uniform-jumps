import JumpUniformCompactAllLossStrip
import JumpUniformWidthExpansion
import JumpUniformUpperPowerLarge
import JumpWidthPowerExtension

set_option maxHeartbeats 1200000
noncomputable section
open Classical MeasureTheory Set LPP.Shape LPP.Landscape
namespace KpzJumpAudit.FiniteLPP

/-- Actual compact-uniform two-sided power comparison of (18.1).
The common r is kept through every scale bound and loss estimate. -/
theorem uniform_width_power_both_on_scales (a e : ℝ) (hae : a≤e) (r : ℕ) (hr : 10≤r)
    (hs : ∀ d∈Icc a e, SharedStripBound LPP.uniformWeights d r)
    (C₁ C₂ C₃ L U : ℝ) (hC₁ : 0<C₁) (hC₂ : 0<C₂) (hC₃ : 0<C₃) (hL : 0<L) (hU : 0<U)
    (Hscale : ∀ d∈Icc a e,∀ T : ℕ,0<T →
      let μ := LPP.uniformWeights
      let b := intercept (simplex μ) d
      let A := timeScale T (μ:Measure ℝᵒᵈ) b d
      let W := (timeWidth T (μ:Measure ℝᵒᵈ) b d ((r:ℝ)^4):ℝ)
      (T:ℝ)≤C₁*W*A^2 ∧ A^2≤C₂*W ∧ W≤C₃*A^2 ∧
        L*T*deficitWidth μ d (A/T)≤W ∧ W≤U*T*deficitWidth μ d (A/T))
    (Hloss : ∀ B : ℝ,1≤B → ∃ T₀ : ℕ, ∃ p : ℝ,0<p ∧ ∀ d∈Icc a e,
      let μ := LPP.uniformWeights
      let b := intercept (simplex μ) d
      let K := (r:ℝ)^4
      ∀ T : ℕ,T₀≤T →
        let W := timeWidth T (μ:Measure ℝᵒᵈ) b d K
        let A := timeScale T (μ:Measure ℝᵒᵈ) b d
        ∃ M : ℕ,∀ N i : ℕ,M≤ i→i+W+M≤N →
          p≤(Measure.infinitePi (fun _ : Site N=>(μ:Measure ℝᵒᵈ))).real
            (segEvent N (middleWindowPred 0 T i W false) b d (-B*A))ᶜ) :
    ∃ κ c C : ℝ,0<κ ∧ κ<1/4 ∧ 0<c ∧ 0<C ∧
      ∀ d∈Icc a e,∀ h T : ℕ,0<h→h≤T→
        let μ := LPP.uniformWeights
        let b := intercept (simplex μ) d
        let W := fun n=>(timeWidth n (μ:Measure ℝᵒᵈ) b d ((r:ℝ)^4):ℝ)
        c*((T:ℝ)/h)^κ*W h≤W T ∧ W T≤C*((T:ℝ)/h)^(1-κ)*W h := by
  let μ := LPP.uniformWeights
  let ν : Measure ℝᵒᵈ := μ
  letI : IsProbabilityMeasure ν := inferInstanceAs (IsProbabilityMeasure μ)
  have hμ : ∀ᵐ w ∂ν,0≤OrderDual.ofDual w ∧ OrderDual.ofDual w≤1 := by
    change ∀ᵐ w ∂μ,w∈Icc (0:ℝ) 1
    rw [← LPP.uniform_conditionB.support];exact Measure.support_mem_ae
  let K := (r:ℝ)^4
  have hK : 1≤K := one_le_pow₀ (by exact_mod_cast (show 1≤r by omega))
  obtain ⟨N,H,hN,hH,Hexpand⟩ := uniform_width_expansion a e hae r hr hs C₂ C₃ hC₂ hC₃
    (fun d hd T hT=>⟨(Hscale d hd T hT).2.1,(Hscale d hd T hT).2.2.1⟩) Hloss
  obtain ⟨κ₁,hκ₁,hκ₁',hκ₁N⟩ := KpzJumpAudit.small_power N 2 hN (by norm_num)
  obtain ⟨J,hJ,κ₂,C,hκ₂,hκ₂',hC,Hupper⟩ :=
    uniform_width_upper_power_on_scales a e hae r C₁ C₂ C₃ L U hC₁ hC₂ hC₃ hL hU Hscale
  let κ := min κ₁ κ₂
  have hκ : 0<κ := lt_min hκ₁ hκ₂
  have hκ' : κ<1/4 := (min_le_left _ _).trans_lt hκ₁'
  have hκN : (N:ℝ)^κ≤2 := (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1≤N by omega)) (min_le_left _ _)).trans hκ₁N
  let d₀ := 1/(C₂*C₃)
  have hd₀ : 0<d₀ := by unfold d₀;positivity
  let c := min 1 (d₀/2)/((H:ℝ)^κ*(H+1))
  have hc : 0<c := by unfold c;positivity
  let C' := max 1 C*(J+1)
  have hC' : 0<C' := by unfold C';positivity
  refine ⟨κ,c,C',hκ,hκ',hc,hC',?_⟩
  intro d hd h T hh hT
  dsimp only
  let b := intercept (simplex μ) d
  let A := fun n=>timeScale n ν b d
  let W := fun n=>(timeWidth n ν b d K:ℝ)
  have hW (n : ℕ) (_ : 0<n) : 1≤W n ∧ W n≤n+1 := by
    constructor
    · unfold W
      exact_mod_cast (show 1≤timeWidth n ν b d K from timeWidth_pos n ν hμ b d K hK)
    · unfold W timeWidth timeBand
      exact_mod_cast (Finset.card_filter_le _ _).trans_eq (by simp)
  have hrem (m n : ℕ) (hm : H≤m) (hmn : m≤n) : d₀*W m≤W n := by
    have hmpos := hH.trans_le hm
    have hnpos := hmpos.trans_le hmn
    have hA (t : ℕ) : 0≤A t := zero_le_one.trans (timeScale_ge_one t ν b d)
    have HA := timeScale_mono ν b d hmn
    have HH := pow_le_pow_left₀ (hA m) HA 2
    have H₁ := (Hscale d hd m hmpos).2.2.1
    have H₂ := (Hscale d hd n hnpos).2.1
    change W m≤C₃*(A m)^2 at H₁
    change (A n)^2≤C₂*W n at H₂
    unfold d₀
    change (A m)^2≤(A n)^2 at HH
    have hh' := mul_le_mul_of_nonneg_left (HH.trans H₂) hC₃.le
    rw [show 1/(C₂*C₃)*W m=W m/(C₂*C₃) by ring]
    apply (div_le_iff₀ (by positivity : 0<C₂*C₃)).2
    nlinarith only [H₁,hh']
  have hstep (m : ℕ) (hm : H≤m) : (2:ℝ)*W m≤W (N*m) := by
    have H' : 2*timeWidth m ν b d K≤timeWidth (N*m) ν b d K := (Hexpand d hd m hm).le
    unfold W
    exact_mod_cast H' 
  have Hlower := KpzJumpAudit.geometric_time_lower W N H 2 d₀ κ hN hH (by norm_num) hd₀ hκ hκN
    (fun n=>by unfold W;positivity) hstep hrem
  have Hsmall := KpzJumpAudit.extend_width_lower W H (d₀/2) κ hH (by positivity) hκ.le hW Hlower h T hh hT
  have Hlarge := KpzJumpAudit.extend_width_upper W J C (1-κ₂) hJ hC (by linarith) hW (Hupper d hd) h T hh hT
  have hR : 1≤(T:ℝ)/h := (le_div_iff₀ (by exact_mod_cast hh : (0:ℝ)<h)).2 (by rw [one_mul];exact_mod_cast hT)
  have hRpow : ((T:ℝ)/h)^(1-κ₂)≤((T:ℝ)/h)^(1-κ) :=
    Real.rpow_le_rpow_of_exponent_le hR (by linarith [min_le_right κ₁ κ₂])
  refine ⟨Hsmall,Hlarge.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRpow hC'.le) (by unfold W;positivity)

#print axioms uniform_width_power_both_on_scales
end KpzJumpAudit.FiniteLPP
