import JumpMiddlePadded
import JumpSharedStrip
import JumpCompactRecordLoss
import JumpCompactInputConstants
import JumpRecordWidth
import JumpSlabProbability

noncomputable section
open MeasureTheory Set LPP.Shape
namespace KpzJumpAudit.FiniteLPP

/-- The common loss at a record (§14, P2) for a fixed ConditionB
slope and a width-W_T initial or terminal interval in the padded
iid array. The only scale hypothesis is the stated record ratio
(14.1). The constants are fixed before T is chosen. -/
theorem conditionB_common_record_loss_uniform (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : LPP.ConditionB μ) (D a₀ : ℝ) (hD : 0≤D) (ha₀ : 0 < a₀) (r : ℕ) (hr : 10≤r)
    (hshared : ∀ d : ℝ,|LPP.Landscape.intercept (simplex μ) d|+|d|≤D → SharedStripBound μ d r) :
    ∃ Q L : ℕ, ∃ A₀ α : ℝ, 0 < α ∧ ∀ d : ℝ,|LPP.Landscape.intercept (simplex μ) d|+|d|≤D →
      let b := LPP.Landscape.intercept (simplex μ) d
      let K := (r:ℝ)^4
      ∀ T : ℕ,
        let W := timeWidth T (μ : Measure ℝᵒᵈ) b d K
        let A := timeScale T (μ : Measure ℝᵒᵈ) b d
        A₀ ≤ A →
        (∀ h ≤ T,0 < h → (timeWidth h (μ : Measure ℝᵒᵈ) b d K:ℝ)/W ≥ a₀*(timeScale h (μ : Measure ℝᵒᵈ) b d/A)^2) →
        ∃ u m : ℕ,0 < u ∧ 0 < m ∧ u+m+u ≤ T ∧
          ∀ N i : ℕ, T ≤ N → ∀ terminal : Bool,
          let v := (preferredPos T (μ : Measure ℝᵒᵈ) b d:ℝ)/T
          let x0 := if terminal then (i:ℝ)-v*(u+m) else (i:ℝ)-v*u
          let x1 := (N:ℝ)-v*T-(x0+W)
          u+L*W+⌊v*m⌋₊+1 ≤ i →
          i+⌊v*m⌋₊+(2*L+3)*Q*timeWidth u (μ : Measure ℝᵒᵈ) b d K+(u+m+u) ≤ N →
          (if terminal then (T:ℝ) ≤ x0 ∧ 8*(r:ℝ)^2*W+2*W+2*T ≤ x1 ∧
            x1+W ≤ (N:ℝ)-3*T-16*(r:ℝ)^2*W
           else 8*(r:ℝ)^2*W+2*W+2*T ≤ x0 ∧
            x0+W ≤ (N:ℝ)-3*T-16*(r:ℝ)^2*W) →
          α ≤ (Measure.infinitePi (fun _ : Site N => (μ : Measure ℝᵒᵈ))).real
            (segEvent N (middleWindowPred u m i W terminal) b d (-A/8))ᶜ := by
  letI hd : IsProbabilityMeasure (μ : Measure ℝᵒᵈ) := inferInstanceAs (IsProbabilityMeasure μ)
  let ν : Measure ℝᵒᵈ := μ
  letI : IsProbabilityMeasure ν := hd
  have hμ' : ∀ᵐ w ∂ν,0 ≤ OrderDual.ofDual w ∧ OrderDual.ofDual w ≤ 1 := by
    change ∀ᵐ w ∂μ,w∈Icc (0:ℝ) 1
    rw [←hμ.support];exact Measure.support_mem_ae
  obtain ⟨p₀,hp₀,hrecordProb⟩ := conditionB_record_endpoint_loss_bounded μ hμ D hD
  have hr0 : (0:ℝ)<r := by exact_mod_cast (show 0<r by omega)
  let K := (r:ℝ)^4
  let η := (r:ℝ)^5
  let κ := η/(16*(8*(r:ℝ)^2+1))
  let rate := Real.log 100/(3*η)
  have hrate : 0<rate := by unfold rate η;positivity
  have hκ : 0<κ := by unfold κ η;positivity
  have hK : 1 ≤ K := one_le_pow₀ (by exact_mod_cast (show 1 ≤ r by omega))
  let δ := min (1/16:ℝ) (p₀/(128*(K+1)))
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ8 : 8*δ < 1 := by have H := min_le_left (1/16:ℝ) (p₀/(128*(K+1))); linarith
  have hδp : 32*(K+1)*δ ≤ p₀/2 := by
    have H := min_le_right (1/16:ℝ) (p₀/(128*(K+1)))
    have HH := (le_div_iff₀ (by positivity : 0 < 128*(K+1))).mp H
    nlinarith only [HH,hp₀]
  obtain ⟨Q,hQ⟩ := exists_nat_gt (1/(a₀*δ^2))
  have hQ' : 1 ≤ (Q:ℝ)*(a₀*δ^2) := by
    have H := (div_lt_iff₀ (by positivity : 0 < a₀*δ^2)).mp hQ
    exact H.le
  let C := 300*Real.exp (2*rate)
  let z := max 1 (Real.log (2*C)/rate)
  have hz : 1 ≤ z := le_max_left _ _
  have hz' : Real.log (2*C) ≤ rate*z := by
    have h : Real.log (2*C)/rate≤z := le_max_right _ _
    rw [mul_comm rate z]
    exact (div_le_iff₀ hrate).mp h
  have htail : C*Real.exp (-rate*z) ≤ 1/2 := by
    have H := Real.exp_le_exp.mpr (show -rate*z ≤ -Real.log (2*C) by linarith only [hz'])
    have HC : 0 < C := by unfold C;positivity
    calc
      _ ≤ C*Real.exp (-Real.log (2*C)) := mul_le_mul_of_nonneg_left H HC.le
      _ = 1/2 := by rw [Real.exp_neg,Real.exp_log (by positivity : 0 < 2*C)];field_simp
  obtain ⟨L,hL⟩ := exists_nat_gt ((z+1/8)/κ)
  have hL' : z+1/8 < κ*L := by
    rw [mul_comm κ (L:ℝ)]
    exact (div_lt_iff₀ hκ).mp hL
  let A₀ := max 2 ((2+D)/δ+1)
  let α := (1/2:ℝ)*(p₀/2)^(Q*((2*L+3)*Q))
  refine ⟨Q,L,A₀,α,by unfold α;positivity,?_⟩
  intro d hd'
  obtain ⟨_,_,_,hstart,hend⟩ := hshared d hd'
  specialize hrecordProb d hd'
  let b := LPP.Landscape.intercept (simplex μ) d
  try dsimp only
  intro T
  try dsimp only
  intro hA hratio
  let W := timeWidth T ν b d K
  let A := timeScale T ν b d
  have hA2 : 2 ≤ A := (le_max_left _ _).trans hA
  have hApos : 0 < A := by linarith only [hA2]
  obtain ⟨t,ht,hAt,hprob⟩ := hrecordProb T hA2
  have hsmall : timeScale 1 ν b d < δ*A := by
    have H : (2+D)/δ+1 ≤ A := (le_max_right _ _).trans hA
    have H₀ : timeScale 1 ν b d≤2+D := by have hh := @timeScale_bounded_coefficients ν hd hμ' b d D hd' 1; norm_num at hh;linarith
    have H' : timeScale 1 ν b d/δ < A := (div_le_div_of_nonneg_right H₀ hδ.le).trans_lt (by linarith only [H])
    simpa only [mul_comm A δ] using (div_lt_iff₀ hδ).mp H'
  obtain ⟨u,hu,hut,hAu,hAu',hWu⟩ := record_width_smaller_scale ν hμ' b d K a₀ δ
    hK ha₀ hδ hδ8 T t ht hAt hsmall hratio
  let m := t-2*u
  have hm : 0 < m := by unfold m;omega
  have htm : u+m+u=t := by unfold m;omega
  have htmT : u+m+u ≤ T := htm.trans_le ht
  have hT : 0 < T := by omega
  let w := timeWidth u ν b d K
  have hW : 0 < W := timeWidth_pos T ν hμ' b d K hK
  have hW0 : (0:ℝ) < W := by exact_mod_cast hW
  have hcov : W ≤ Q*w := by
    have H := (le_div_iff₀ hW0).mp hWu
    have H' := mul_le_mul_of_nonneg_left H (show 0 ≤ (Q:ℝ) by positivity)
    have H'' := mul_le_mul_of_nonneg_right hQ' hW0.le
    have hh : (W:ℝ) ≤ Q*w := by nlinarith only [H',H'']
    exact_mod_cast hh
  have hsmall' : 2*(K+1)*timeScale u ν b d ≤ (p₀/2)*(A/8) := by
    have H := mul_le_mul_of_nonneg_left hAu' (show 0 ≤ 2*(K+1) by positivity)
    have H' := mul_le_mul_of_nonneg_right hδp hApos.le
    nlinarith only [H,H']
  refine ⟨u,m,hu,hm,htmT,?_⟩
  intro N i hTN terminal
  try dsimp only
  intro hpad hN hstrip
  let v := (preferredPos T ν b d:ℝ)/T
  let x0 := if terminal then (i:ℝ)-v*(u+m) else (i:ℝ)-v*u
  let x1 := (N:ℝ)-v*T-(x0+W)
  have htail' : (Measure.infinitePi (fun _ : Site N => ν)).real
      (if terminal then normalizedTerminalStrip N T ν b d K κ x0 z
       else normalizedStartStrip N T ν b d K κ x0 z) ≤ 1/2 := by
    cases terminal
    · have H := hstart N T hT x0 z hz hstrip.1 hstrip.2
      have H' : 300*Real.exp (-rate*z) ≤ C*Real.exp (-rate*z) := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        unfold C
        nlinarith only [Real.one_le_exp (by positivity : 0 ≤ 2*rate)]
      exact H.trans (H'.trans htail)
    · have H := hend N T hT hTN x0 z hz hstrip.1 hstrip.2
      exact H.trans htail
  have hprob' : ∀ y : Fin (u+m+u+1),p₀ ≤ (Measure.infinitePi (fun _ : Site (u+m+u) => ν)).real
      {ω | endpointScore y ω b d < -A/4} := by rw [htm]; exact hprob
  have H := middle_padded_window_loss N T u m i L Q ν hμ' b d K κ z p₀ (p₀/2)
    hK (by positivity) (by linarith only [hp₀]) hκ.le hL' htmT hTN terminal
    (conditionB_nonpositive_all μ hμ d u) hsmall' hcov hpad hN hprob' htail'
  change α ≤ _
  unfold α
  rw [show p₀-p₀/2=p₀/2 by ring] at H
  exact H

#print axioms conditionB_common_record_loss_uniform
end KpzJumpAudit.FiniteLPP
