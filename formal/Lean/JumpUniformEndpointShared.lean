import JumpUniformUpperPowerLarge
import JumpUniformContactRadius
import JumpUniformCompactAllLossStrip
import JumpDerivativeMagnitude

set_option maxHeartbeats 1600000
noncomputable section
open Classical MeasureTheory Set LPP.Shape LPP.Landscape
namespace KpzJumpAudit.FiniteLPP

/-- At BOTH endpoints of any specified sufficiently small W_T/T
contact neighborhood, the derivative has magnitude bounded below
by a constant times A_T^{-1}. Same common r for all estimates. -/
theorem uniform_neighbor_endpoint_on_scales (a e : ℝ) (hae:a≤e) (r : ℕ)
    (C₁ C₂ C₃ L U c₀ : ℝ) (hC₁:0<C₁) (hC₂:0<C₂) (hC₃:0<C₃) (hL:0<L) (hU:0<U) (hc₀:0<c₀)
    (Hscale : ∀ d∈Icc a e,∀ T : ℕ,0<T →
      let μ := LPP.uniformWeights
      let b := intercept (simplex μ) d
      let A := timeScale T (μ:Measure ℝᵒᵈ) b d
      let W := (timeWidth T (μ:Measure ℝᵒᵈ) b d ((r:ℝ)^4):ℝ)
      (T:ℝ)≤C₁*W*A^2 ∧ A^2≤C₂*W ∧ W≤C₃*A^2 ∧
        L*T*deficitWidth μ d (A/T)≤W ∧ W≤U*T*deficitWidth μ d (A/T)) :
    ∃ T₀ : ℕ,∃ c K C : ℝ,0<c ∧ c≤c₀ ∧ 0<K ∧ 0<C ∧
    ∀ d∈Icc a e,∀ T : ℕ,T₀≤T→
      let μ := LPP.uniformWeights
      let b := intercept (simplex μ) d
      let A := timeScale T (μ:Measure ℝᵒᵈ) b d
      let W := (timeWidth T (μ:Measure ℝᵒᵈ) b d ((r:ℝ)^4):ℝ)
      ∀ x, |x-uniformContact d|=c*W/T →
        x∈Ioo (0:ℝ) 1 ∧ K/A≤|deriv (simplex μ) x-d| ∧ |deriv (simplex μ) x-d|≤C/A := by
  let μ := LPP.uniformWeights
  let hμ := LPP.uniform_conditionB
  obtain ⟨H,hH,κ,D,hκ,hκ',hD,Hpower⟩ :=
    uniform_width_upper_power_on_scales a e hae r C₁ C₂ C₃ L U hC₁ hC₂ hC₃ hL hU Hscale
  obtain ⟨J,c₁,C,hc₁,hC,Hradius⟩ := uniform_contact_radius_compact a e hae r C₃ hC₃
    (fun d hd T hT=>(Hscale d hd T hT).2.2.1)
  let c := min c₀ c₁
  have hc : 0<c := lt_min hc₀ hc₁
  obtain ⟨N,hN,HN⟩ := KpzJumpAudit.neighbor_power_selection κ D (L*c/2) hκ hD (by positivity)
  let K := 1/(N*c*C₃)
  have hK : 0<K := by unfold K;positivity
  refine ⟨max H J,c,K,C,hc,min_le_left _ _,hK,hC,?_⟩
  intro d hd T hT
  dsimp only
  let b := intercept (simplex μ) d
  let A := fun n=>timeScale n (μ:Measure ℝᵒᵈ) b d
  let W := fun n=>(timeWidth n (μ:Measure ℝᵒᵈ) b d ((r:ℝ)^4):ℝ)
  let v := uniformContact d
  have hTpos : 0<T := hH.trans_le ((le_max_left _ _).trans hT)
  have hTr : 0<(T:ℝ) := by exact_mod_cast hTpos
  have hNr : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hTn : T≤N*T := by simpa using Nat.mul_le_mul_right T (show 1≤N by omega)
  have hTnPos : 0<N*T := hTpos.trans_le hTn
  have hA (n:ℕ):0<A n := zero_lt_one.trans_le (timeScale_ge_one n _ _ _)
  have hS := Hscale d hd T hTpos
  have hW : 0<W T := pos_of_mul_pos_right ((sq_pos_of_pos (hA T)).trans_le hS.2.1) hC₂.le
  have hSn := Hscale d hd (N*T) hTnPos
  have hpow := Hpower d hd T (N*T) ((le_max_left _ _).trans hT) hTn
  change W (N*T)≤D*((((N*T:ℕ):ℝ))/T)^(1-κ)*W T at hpow
  rw [show (((N*T:ℕ):ℝ))/T=(N:ℝ) by push_cast;field_simp] at hpow
  have hnW : W (N*T)≤(L*c/2)*N*W T := hpow.trans (mul_le_mul_of_nonneg_right HN hW.le)
  let Z := deficitWidth μ d (A (N*T)/(N*T:ℕ))
  have hZ : L*((N*T:ℕ):ℝ)*Z≤W (N*T) := hSn.2.2.2.1
  have hZ' : Z≤c*W T/(2*T) := by
    apply (le_div_iff₀ (by positivity : 0<2*(T:ℝ))).2
    push_cast at hZ
    have hh := hZ.trans hnW
    have hh' : Z*(2*T)≤c*W T := by
      apply le_of_mul_le_mul_left _ (by positivity : 0<L*N)
      nlinarith only [hh]
    exact hh'
  intro x hx
  change |x-v|=c*W T/T at hx
  have hxR : |x-v|≤2*c*W T/T := by
    rw [hx]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith : c≤2*c) hW.le) hTr.le
  have hc₁' : c≤c₁ := min_le_right _ _
  have hxR' : |x-v|≤2*c₁*W T/T := hxR.trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith : 2*c≤2*c₁) hW.le) hTr.le)
  have hrad := Hradius d hd T ((le_max_right _ _).trans hT) x hxR' 
  have hv : v∈deficitSet μ d (A (N*T)/(N*T:ℕ)) := ⟨(uniformContact_spec d).1,
    by rw [(uniformContact_spec d).2];exact div_nonneg (hA _).le (by positivity)⟩
  have hdef : A (N*T)/(N*T:ℕ)<shapeDeficit μ d x := by
    by_contra! H'
    have hxS : x∈deficitSet μ d (A (N*T)/(N*T:ℕ)) := ⟨⟨hrad.1.1.le,hrad.1.2.le⟩,H'⟩
    have hdist := distance_le_deficitWidth μ d _ x v hxS hv
    change |x-v|≤Z at hdist
    rw [hx] at hdist
    have hhalf := hdist.trans hZ'
    have hp : 0<c*W T/T := div_pos (mul_pos hc hW) hTr
    rw [show c*W T/(2*T)=c*W T/T/2 by ring] at hhalf
    linarith only [hhalf,hp]
  have hmono : A T≤A (N*T) := timeScale_mono _ _ _ hTn
  have hlow : A T/(N*T:ℕ)≤A (N*T)/(N*T:ℕ) := div_le_div_of_nonneg_right hmono (by positivity)
  have htangent := uniform_deficit_derivative_bound d x hrad.1
  rw [hx] at htangent
  let M := |deriv (simplex μ) x-d|
  change shapeDeficit μ d x≤M*(c*W T/T) at htangent
  have hM : 0≤M := abs_nonneg _
  have hbound := (hlow.trans hdef.le).trans htangent
  have hWa : W T≤C₃*(A T)^2 := hS.2.2.1
  have hbound' : A T/(N*T:ℕ)≤M*(c*(C₃*(A T)^2)/T) := hbound.trans
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hWa hc.le) hTr.le) hM)
  have hineq : 1≤M*(N*c*C₃*A T) := by
    push_cast at hbound'
    have H' := (div_le_iff₀ (by positivity : 0<(N:ℝ)*T)).1 hbound'
    have hEq : M*(c*(C₃*(A T)^2)/T)*((N:ℝ)*T)=M*(N*c*C₃*A T)*A T := by field_simp <;> ring
    rw [hEq] at H'
    apply le_of_mul_le_mul_right _ (hA T)
    simpa only [one_mul] using H'
  have hKlow : K/A T≤M := by
    unfold K
    rw [div_div]
    apply (div_le_iff₀ (mul_pos (mul_pos (mul_pos hNr hc) hC₃) (hA T))).2
    exact hineq
  exact ⟨hrad.1,hKlow,hrad.2.2⟩

#print axioms uniform_neighbor_endpoint_on_scales
end KpzJumpAudit.FiniteLPP
