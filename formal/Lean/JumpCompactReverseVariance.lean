import JumpRecordAlgebra
import JumpRecordVLower
import JumpCompactP2Full
import JumpCompactTerminalProb
import JumpReversePadding
import JumpReverseTailChoice

noncomputable section
open Real MeasureTheory Set LPP.Stationary LPP.Directional LPP.Shape
open scoped ENNReal
namespace KpzJumpAudit.FiniteLPP

/-- Reverse width inequality of §14 in the real iid fixed-law model.
Uses a single shared strip scale for common losses and tube tails. -/
theorem conditionB_scale_sq_le_width_bounded (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : LPP.ConditionB μ) (D : ℝ) (hD : 0≤D) (r : ℕ) (hr : 10≤r)
    (hs : ∀ d : ℝ,|LPP.Landscape.intercept (simplex μ) d|+|d|≤D → SharedStripBound μ d r) :
    ∃ C : ℝ,0<C ∧ ∀ d : ℝ,|LPP.Landscape.intercept (simplex μ) d|+|d|≤D → ∀ T : ℕ,
      let b := LPP.Landscape.intercept (simplex μ) d
      let K := (r:ℝ)^4
      (timeScale T (μ : Measure ℝᵒᵈ) b d)^2 ≤ C*(timeWidth T (μ : Measure ℝᵒᵈ) b d K:ℝ) := by
  letI hd : IsProbabilityMeasure (μ : Measure ℝᵒᵈ) := inferInstanceAs (IsProbabilityMeasure μ)
  let δ : Measure ℝᵒᵈ := μ
  letI : IsProbabilityMeasure δ := hd
  let K := (r:ℝ)^4
  let κ := (r:ℝ)^5/(16*(8*(r:ℝ)^2+1))
  have hr0 : (0:ℝ)<r := by exact_mod_cast (show 0<r by omega)
  have hκ : 0<κ := by unfold κ;positivity
  have hK : 3≤K := by
    have H : (10:ℝ)≤r := by exact_mod_cast hr
    have H' := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤10) H 4
    norm_num at H'
    exact (by norm_num : (3:ℝ)≤10000).trans H'
  have hμ' : ∀ᵐ w ∂δ,0≤OrderDual.ofDual w ∧ OrderDual.ofDual w≤1 := by
    change ∀ᵐ w ∂μ,w∈Icc (0:ℝ) 1
    rw [←hμ.support];exact Measure.support_mem_ae
  obtain ⟨A₀,α,hα,hrecord⟩ := conditionB_common_record_loss_long_uniform μ hμ D 1 hD (by norm_num) r hr hs
  obtain ⟨c,C,B,hc,hC,hB,HTerm⟩ := conditionB_terminal_confinement_uniform μ hμ D 1 hD (by norm_num) r hr hs
  let M₀ := squareTailConstant c (max 1 C)*(2+κ/2)
  obtain ⟨z,hz,hsmall⟩ := reverse_small_error c C M₀ α hc hα
  let e := C*exp (-c*√z)
  let ρ := 6*z/κ+1
  have hρ : 0≤ρ := by unfold ρ; positivity
  let L₀ := 6*B*√(ρ+3)+4*B*√(2*ρ+2)
  let L := 16*L₀/α
  have hL : 0≤L := by unfold L L₀; positivity
  refine ⟨max 1 (max ((max 0 A₀)^2) (L^2)),(by norm_num : (0:ℝ)<1).trans_le (le_max_left _ _),?_⟩
  intro d hd'
  let b := LPP.Landscape.intercept (simplex μ) d
  let p := label μ d
  have hb : price μ p=b := price_label hμ d
  have hpd : p-b=d := by unfold p b; rw [←price_label hμ d]; exact slope_label hμ d
  have hpd' : p-b=d := hpd
  obtain ⟨ν,hν,hi,he,hmax,hconf⟩ := HTerm d hd'
  specialize hrecord d hd'
  let A (T : ℕ) := timeScale T δ b d
  let W (T : ℕ) := timeWidth T δ b d K
  have hA (T : ℕ) : 1≤A T := timeScale_ge_one T δ b d
  have hW (T : ℕ) : 0<W T := timeWidth_pos T δ hμ' b d K (by linarith)
  apply reverse_record_aggregate A W (fun T => (by norm_num : (0:ℝ)≤1).trans (hA T)) hW A₀ L hL
  intro T hlarge hratio hrecratio
  have hWA : √(W T:ℝ)≤A T := ratio_sqrt_le _ _ (by linarith only [hA T]) (by exact_mod_cast hW T) hratio
  obtain ⟨t,h,Bpad,ht,hh,hth,hP2⟩ := hrecord T hlarge hrecratio
  have hT : 0<T := by omega
  let R := ρ*(W T:ℝ)
  let J := Bpad+(16*r^2+3)*W T+5*T
  let j := J
  let j' := j+⌈2*R⌉₊+1
  let N := j'+W T+J
  have hJB : Bpad≤J := by unfold J; omega
  have hJpad : (16*r^2+3)*W T+5*T≤J := by unfold J;omega
  have hJT : T≤J := by unfold J;omega
  have hj : h≤j := by unfold j;omega
  have hj' : h≤j' := by unfold j';omega
  have htN : t+h≤N := by unfold N;omega
  have ht2N : t+2*h≤N := by unfold N;omega
  have hp : j+h≤N := by unfold N j';omega
  have hp' : j'+h≤N := by unfold N;omega
  have hTN : T≤N := by unfold N;omega
  have hJN : j+W T+J≤N := by unfold N j';omega
  have hv : 0≤(preferredPos T δ b d:ℝ)/T ∧ (preferredPos T δ b d:ℝ)/T≤1 := by
    refine ⟨by positivity,?_⟩
    apply (div_le_iff₀ (by exact_mod_cast hT : (0:ℝ)<T)).mpr
    rw [one_mul]
    exact_mod_cast preferredPos_le T δ b d
  have hpad₁ := station_padding r (W T) T t h j J N ((preferredPos T δ b d:ℝ)/T)
      hv (by omega) hJpad (by rfl : J≤j) hJN
  have hpad₂ := station_padding r (W T) T t h j' J N ((preferredPos T δ b d:ℝ)/T)
      hv (by omega) hJpad (by unfold j' j;omega) (by rfl : j'+W T+J≤N)
  have hTail : ∀ a≥1,(ν : Measure State).real (terminalBad (T:=T) htN hj hp δ p b K κ a)≤C*exp (-c*√a) := by
    intro a ha
    exact hconf N T t h j htN hj hp (by omega) hT hTN a ha (by simpa using hWA) hpad₁.1 hpad₁.2
  have hTail' : ∀ a≥1,(ν : Measure State).real (terminalBad (T:=T) htN hj' hp' δ p b K κ a)≤C*exp (-c*√a) := by
    intro a ha
    exact hconf N T t h j' htN hj' hp' (by omega) hT hTN a ha (by simpa using hWA) hpad₂.1 hpad₂.2
  have hm (x : LPP.Site) (k : ℕ) : eLpNorm (centeredMax p b x (1,-1) k) 2 (ν : Measure State) ≤ENNReal.ofReal (2*B*√(k:ℝ)) := by
    have H := hmax x (1,-1) (Or.inr (Or.inr rfl)) 2 (by norm_num) k
    rw [hb] at H
    simpa [mul_comm B (2:ℝ)] using H
  have he' : ∀ x y : LPP.Site,(∫ s,increment s x y ∂(ν : Measure State))=p*(y-x).1+b*(y-x).2 := by
    intro x y
    have H := he x y
    change (∫ s,increment s x y ∂(ν : Measure State))=p*(y-x).1+price μ p*(y-x).2 at H
    rw [hb] at H
    exact H
  obtain ⟨hsep,hceil,hgap⟩ := station_gap (W T) (hW T) ρ hρ j
  have hsep' : 2*R < |(j:ℝ)-j'| := by simpa only [j',R,Nat.add_assoc] using hsep
  have H := terminal_parallel_L1 μ hμ hν htN ht2N hj hj' hp hp' hT (by omega : h≤T) p b K κ c C B z hK hκ hc hC.le hB.le hz hm hi he' hTail hTail'
  rw [hpd'] at H
  have H' := H hsep'
  have hP : α≤(Measure.infinitePi (fun _ : Site N => δ)).real
    (segEvent N (middleWindowPred t h j (W T) true) b d (-(A T)/8))ᶜ := by
    have H := hP2 1 N j (by unfold j;omega) (by change j+1*W T+Bpad≤N;simp only [one_mul];omega) true
    change α^1≤(Measure.infinitePi (fun _ : Site N => δ)).real
      (segEvent N (middleWindowPred t h j (1*W T) true) b d (-(A T)/8))ᶜ at H
    simpa only [pow_one,one_mul] using H
  have hLp : MemLp (terminalMaxScore htN hj hp p b δ false) 2 (ν : Measure State) :=
    (terminal_max_second_moment htN hj hp δ p b K κ c C hκ.le hc hC.le hTail false).trans_lt ENNReal.ofReal_lt_top
  have hiV := hLp.integrable (by norm_num)
  have hLo := record_window_free_L1 μ hν htN hj hp p b (A T) α (W T) (hW T)
    (by linarith only [hA T]) hα.le (by rw [hpd'];exact hP) hiV
  change α*(A T/8)≤_ at hLo
  have hCe : √(⌈R+2*W T⌉₊:ℝ)≤√(ρ+3)*√(W T:ℝ) := by
    rw [←Real.sqrt_mul (by linarith : 0≤ρ+3)]
    exact Real.sqrt_le_sqrt (by simpa only [R] using hceil)
  have hGa : √(((j:ℤ)-j').natAbs:ℝ)≤√(2*ρ+2)*√(W T:ℝ) := by
    rw [← Real.sqrt_mul (by linarith : 0≤2*ρ+2)]
    exact Real.sqrt_le_sqrt (by simpa only [j',R,Nat.add_assoc] using hgap)
  change (∫ s,|terminalMaxScore htN hj hp p b δ false s| ∂(ν : Measure State))≤
    4*(2*(M₀*A T)*√e+z*A T*e)+6*B*√(⌈R+2*W T⌉₊:ℝ)+4*B*√(((j:ℤ)-j').natAbs:ℝ) at H'
  have hErr : 4*(2*(M₀*A T)*√e+z*A T*e)≤α/16*A T := by
    have HH := mul_le_mul_of_nonneg_right hsmall.le (by linarith only [hA T])
    change 4*(2*M₀*√e+z*e)*A T≤_ at HH
    nlinarith only [HH]
  have hCe' := mul_le_mul_of_nonneg_left hCe (show 0≤6*B by positivity)
  have hGa' := mul_le_mul_of_nonneg_left hGa (show 0≤4*B by positivity)
  have Hfinal : α/16*A T≤L₀*√(W T:ℝ) := by
    unfold L₀
    nlinarith only [hLo,H',hErr,hCe',hGa']
  unfold L
  have := (le_div_iff₀ hα).mpr (show A T*α≤16*L₀*√(W T:ℝ) by nlinarith only [Hfinal])
  calc
    A T ≤ 16*L₀*√(W T:ℝ)/α := this
    _ = 16*L₀/α*√(W T:ℝ) := by ring

#print axioms conditionB_scale_sq_le_width_bounded
end KpzJumpAudit.FiniteLPP
