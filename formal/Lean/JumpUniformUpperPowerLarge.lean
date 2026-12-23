import JumpUniformSublevelGrowth
import JumpGeometricTimePower

set_option maxHeartbeats 1200000
noncomputable section
open MeasureTheory Set Real LPP.Shape LPP.Landscape
namespace KpzJumpAudit.FiniteLPP

/-- The upper power in §18.1 on all sufficiently large lower scales,
uniform for the actual fixed Uniform environment. -/
theorem uniform_width_upper_power_on_scales (a e : ℝ) (hae : a≤e) (r : ℕ)
    (C₁ C₂ C₃ L U : ℝ) (hC₁ : 0<C₁) (hC₂ : 0<C₂) (hC₃ : 0<C₃)
    (hL : 0<L) (hU : 0<U)
    (Hscale : ∀ d∈Icc a e,∀ T : ℕ,0<T →
      let μ := LPP.uniformWeights
      let b := intercept (simplex μ) d
      let A := timeScale T (μ:Measure ℝᵒᵈ) b d
      let W := (timeWidth T (μ:Measure ℝᵒᵈ) b d ((r:ℝ)^4):ℝ)
      (T:ℝ)≤C₁*W*A^2 ∧ A^2≤C₂*W ∧ W≤C₃*A^2 ∧
        L*T*deficitWidth μ d (A/T)≤W ∧ W≤U*T*deficitWidth μ d (A/T)) :
    ∃ H : ℕ,0<H ∧ ∃ κ C : ℝ,
      0<κ ∧ κ<1/4 ∧ 0<C ∧
    ∀ d∈Icc a e,∀ h T : ℕ,H≤h→h≤T→
      let μ := LPP.uniformWeights
      let b := intercept (simplex μ) d
      let W := fun n=>(timeWidth n (μ:Measure ℝᵒᵈ) b d ((r:ℝ)^4):ℝ)
      W T≤C*((T:ℝ)/h)^(1-κ)*W h := by
  let μ := LPP.uniformWeights
  let hμ := LPP.uniform_conditionB
  obtain ⟨D,E,hD,hE,HR⟩ := uniform_scale_time_ratio_compact (Icc a e) r C₁ C₂ C₃ L U hC₁ hC₂ hC₃ hL hU Hscale
  obtain ⟨T₀,c,hc,HG⟩ := uniform_deficit_width_growth_compact a e hae
  let H := T₀+1
  let N := ⌈4*E^2⌉₊+2
  have hN : 1<N := by unfold N;omega
  have hNr : (1:ℝ)<N := by exact_mod_cast hN
  have hNbound : 4*E^2≤(N:ℝ) := by
    unfold N
    push_cast
    linarith [Nat.le_ceil (4*E^2)]
  have hNhalf : E*Real.sqrt N≤(N:ℝ)/2 := by
    have hs := Real.sq_sqrt (by positivity : 0≤(N:ℝ))
    by_contra! H'
    have Hsq := sq_lt_sq' (by nlinarith [Real.sqrt_nonneg (N:ℝ),mul_nonneg hE.le (Real.sqrt_nonneg (N:ℝ))]) H'
    have hm := mul_le_mul_of_nonneg_right hNbound (by positivity : 0≤(N:ℝ))
    nlinarith only [Hsq,hm,hs,show (E*Real.sqrt N)^2=E^2*(Real.sqrt N)^2 by ring]
  let q := 1+c
  have hq : 1<q := by unfold q;linarith
  obtain ⟨κ,hκ,hκ',hκq⟩ := KpzJumpAudit.small_power N q hN hq
  let R := max 1 E
  have hR : 0<R := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨H,by unfold H;omega,κ,U*(q*R)/L,hκ,hκ',by positivity,?_⟩
  intro d hd h T hh hT
  dsimp only
  let b := intercept (simplex μ) d
  let A := fun n=>timeScale n (μ:Measure ℝᵒᵈ) b d
  let W := fun n=>(timeWidth n (μ:Measure ℝᵒᵈ) b d ((r:ℝ)^4):ℝ)
  let s := fun n=>A n/(n:ℝ)
  let Z := fun n=>deficitWidth μ d (s n)
  have hA (n : ℕ) : 0<A n := zero_lt_one.trans_le (timeScale_ge_one n _ b d)
  have hs (n : ℕ) (hn : 0<n) : 0<s n := div_pos (hA n) (by exact_mod_cast hn)
  have hZ (n : ℕ) : 0≤Z n := by
    obtain ⟨v,hv,hv0⟩ := deficit_contact μ hμ d
    have hv' : v∈deficitSet μ d (s n) := ⟨hv,by rw [hv0];exact div_nonneg (hA n).le (by positivity)⟩
    simpa only [sub_self,abs_zero] using distance_le_deficitWidth μ d (s n) v v hv' hv'
  have hstep (n : ℕ) (hn : H≤n) : q*Z (N*n)≤Z n := by
    have hnpos : 0<n := by unfold H at hn;omega
    have hnr : (0:ℝ)<n := by exact_mod_cast hnpos
    have hnt : n≤N*n := by simpa using Nat.mul_le_mul_right n (show 1≤N by omega)
    have Hratio' : A (N*n)≤E*Real.sqrt (N:ℝ)*A n := by
      have H' := (HR d hd n (N*n) hnpos hnt).2
      change A (N*n)≤E*Real.sqrt (((N*n:ℕ):ℝ)/n)*A n at H'
      have he : (((N*n:ℕ):ℝ)/n)=(N:ℝ) := by push_cast;field_simp
      rwa [he] at H' 
    have Hs : 2*s (N*n)≤s n := by
      dsimp [s]
      push_cast
      rw [←mul_div_assoc]
      apply (div_le_iff₀ (by positivity : 0<(N:ℝ)*n)).2
      have hsimp : A n / n * ((N:ℝ)*n)=N*A n := by field_simp <;> ring
      rw [hsimp]
      have Hbound := mul_le_mul_of_nonneg_right hNhalf (hA n).le
      linarith only [Hratio',Hbound]
    have Hg := HG d hd (N*n) (show T₀≤N*n from (by unfold H at hn; omega : T₀≤n).trans hnt)
    change q*Z (N*n)≤deficitWidth μ d (2*s (N*n)) at Hg
    have hnT : 0<N*n := Nat.mul_pos (by omega) hnpos
    exact Hg.trans (deficitWidth_mono μ hμ d _ _ (by linarith only [hs (N*n) hnT]) Hs)
  have hrem (n m : ℕ) (hn : H≤n) (hnm : n≤m) (_ : m<N*n) : Z m≤R*Z n := by
    have hnpos : 0<n := by unfold H at hn;omega
    have hmpos := hnpos.trans_le hnm
    have hnr : (0:ℝ)<n := by exact_mod_cast hnpos
    have hmr : (0:ℝ)<m := by exact_mod_cast hmpos
    have hratio : 1≤(m:ℝ)/n := (le_div_iff₀ hnr).2 (by rw [one_mul];exact_mod_cast hnm)
    have ht : Real.sqrt ((m:ℝ)/n)≤(m:ℝ)/n := by
      apply (Real.sqrt_le_iff).2
      exact ⟨by positivity,by nlinarith only [mul_nonneg (sub_nonneg.mpr hratio) (by positivity : 0≤(m:ℝ)/n)]⟩
    have HA := (HR d hd n m hnpos hnm).2
    change A m≤E*Real.sqrt ((m:ℝ)/n)*A n at HA
    have HA' := HA.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht hE.le) (hA n).le)
    have hsRatio : s m≤E*s n := by
      unfold s
      apply (div_le_iff₀ hmr).2
      convert HA' using 1 <;> field_simp <;> ring
    have hsR : s m/s n≤E := (div_le_iff₀ (hs n hnpos)).2 hsRatio
    have h := deficitWidth_compare μ hμ d _ _ (hs n hnpos) (hs m hmpos)
    exact h.trans (mul_le_mul_of_nonneg_right (max_le_max le_rfl hsR) (hZ n))
  have Hpow := KpzJumpAudit.geometric_time_upper Z N H q R κ hN (by unfold H;omega) hq hR hκ hκq hZ hstep hrem h T hh hT
  have hhpos : 0<h := by unfold H at hh;omega
  have hTpos := hhpos.trans_le hT
  have hhr : (0:ℝ)<h := by exact_mod_cast hhpos
  have hTr : (0:ℝ)<T := by exact_mod_cast hTpos
  have HL : L*h*Z h≤W h := (Hscale d hd h hhpos).2.2.2.1
  have HU : W T≤U*T*Z T := (Hscale d hd T hTpos).2.2.2.2
  let X := (T:ℝ)/h
  have hX : 0<X := by unfold X;positivity
  have HX : X^κ*X^(1-κ)=X := by rw [←Real.rpow_add hX]; ring_nf; simp
  have Hmul := mul_le_mul_of_nonneg_left Hpow (by positivity : 0≤U*h*X^(1-κ))
  have Hright := mul_le_mul_of_nonneg_left HL (by positivity : 0≤U*(q*R)/L*X^(1-κ))
  have Hleft : U*h*X^(1-κ)*(X^κ*Z T)=U*T*Z T := by
    calc
      _=U*h*(X^κ*X^(1-κ))*Z T := by ring
      _=_ := by rw [HX];unfold X;field_simp
  rw [Hleft] at Hmul
  change W T≤U*(q*R)/L*X^(1-κ)*W h
  exact HU.trans (Hmul.trans (by convert Hright using 1 <;> field_simp <;> ring))

#print axioms uniform_width_upper_power_on_scales
end KpzJumpAudit.FiniteLPP
