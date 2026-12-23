import JumpCompactP2Record
import JumpMiddleLongWindow

noncomputable section
open MeasureTheory Set LPP.Shape
namespace KpzJumpAudit.FiniteLPP

/-- Full finite padded common-loss P2: at each sufficiently large
record satisfying (14.1), a single duration works for both orientations
and every interval of k W_T sites. The probability is α^k. The finite
square may be padded on either side by a deterministic margin B, chosen
before k and the position. -/
theorem conditionB_common_record_loss_long_uniform (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : LPP.ConditionB μ) (D a₀ : ℝ) (hD : 0≤D) (ha₀ : 0 < a₀) (r : ℕ) (hr : 10≤r)
    (hshared : ∀ d : ℝ,|LPP.Landscape.intercept (simplex μ) d|+|d|≤D → SharedStripBound μ d r) :
    ∃ A₀ α : ℝ, 0 < α ∧ ∀ d : ℝ,|LPP.Landscape.intercept (simplex μ) d|+|d|≤D →
      let b := LPP.Landscape.intercept (simplex μ) d
      let K := (r:ℝ)^4
      ∀ T : ℕ,
        let W := timeWidth T (μ : Measure ℝᵒᵈ) b d K
        let A := timeScale T (μ : Measure ℝᵒᵈ) b d
        A₀ ≤ A →
        (∀ h ≤ T, 0 < h → (timeWidth h (μ : Measure ℝᵒᵈ) b d K:ℝ)/W ≥
          a₀*(timeScale h (μ : Measure ℝᵒᵈ) b d/A)^2) →
        ∃ u m B : ℕ, 0 < u ∧ 0 < m ∧ u+m+u ≤ T ∧
          ∀ (k N i : ℕ), B ≤ i → i+k*W+B ≤ N → ∀ terminal : Bool,
          α^k ≤ (Measure.infinitePi (fun _ : Site N => (μ : Measure ℝᵒᵈ))).real
            (segEvent N (middleWindowPred u m i (k*W) terminal) b d (-A/8))ᶜ := by
  letI hd : IsProbabilityMeasure (μ : Measure ℝᵒᵈ) := inferInstanceAs (IsProbabilityMeasure μ)
  let ν : Measure ℝᵒᵈ := μ
  letI : IsProbabilityMeasure ν := hd
  have hμ' : ∀ᵐ w ∂ν, 0 ≤ OrderDual.ofDual w ∧ OrderDual.ofDual w ≤ 1 := by
    change ∀ᵐ w ∂μ,w∈Icc (0:ℝ) 1
    rw [←hμ.support];exact Measure.support_mem_ae
  obtain ⟨Q,L,A₀,α,hα,hrecord⟩ := conditionB_common_record_loss_uniform μ hμ D a₀ hD ha₀ r hr hshared
  let K := (r:ℝ)^4
  have hK : 1 ≤ K := one_le_pow₀ (by exact_mod_cast (show 1 ≤ r by omega))
  refine ⟨A₀,α,hα,?_⟩
  intro d hd'
  specialize hrecord d hd'
  let b := LPP.Landscape.intercept (simplex μ) d
  dsimp only
  intro T hA hratio
  let W := timeWidth T ν b d K
  let A := timeScale T ν b d
  obtain ⟨u,m,hu,hm,ht,hwin⟩ := hrecord T hA hratio
  have hT : 0 < T := by omega
  have hW : 0 < W := timeWidth_pos T ν hμ' b d K hK
  let v := (preferredPos T ν b d:ℝ)/T
  have hv : 0 ≤ v ∧ v ≤ 1 := by
    refine ⟨by unfold v; positivity,?_⟩
    apply (div_le_iff₀ (by exact_mod_cast hT : (0:ℝ)<T)).mpr
    rw [one_mul]
    exact_mod_cast preferredPos_le T ν b d
  let w := timeWidth u ν b d K
  let c := ⌊v*m⌋₊
  let B := (16*r^2+3)*W+5*T+u+L*W+c+1+(2*L+3)*Q*w+(u+m+u)
  have hB1 : u+L*W+c+1 ≤ B := by unfold B;omega
  have hB2 : c+(2*L+3)*Q*w+(u+m+u) ≤ B := by unfold B;omega
  have hB3 : (16*r^2+3)*W+5*T ≤ B := by unfold B;omega
  have hB3' : (16*(r:ℝ)^2+3)*W+5*T ≤ B := by exact_mod_cast hB3
  have hBT : T ≤ B := by unfold B;omega
  refine ⟨u,m,B,hu,hm,ht,?_⟩
  intro k N i hi hN terminal
  change i+k*W+B ≤ N at hN
  have hTN : T ≤ N := by omega
  change α^k ≤ (Measure.infinitePi (fun _ : Site N => ν)).real
    (segEvent N (middleWindowPred u m i (k*W) terminal) b d (-A/8))ᶜ
  apply middle_long_window_loss N u m i W k terminal ν b d (-A/8) α hα.le hW
  intro j
  let I := i+j.val*W
  have hI : I≤ i+k*W := by
    have H := Nat.mul_le_mul_right W (Nat.le_of_lt j.isLt)
    unfold I
    omega
  have hIB : B ≤ I := by unfold I;omega
  have hIN : I+B ≤ N := by omega
  have hpad : u+L*W+c+1 ≤ I := hB1.trans hIB
  have hNpad : I+c+(2*L+3)*Q*w+(u+m+u) ≤ N := by omega
  let x0 := if terminal then (I:ℝ)-v*(u+m) else (I:ℝ)-v*u
  let x1 := (N:ℝ)-v*T-(x0+W)
  have hx0lo : (I:ℝ)-T ≤ x0 := by
    have h₁ : (u:ℝ)+(m:ℝ) ≤ T := by exact_mod_cast (show u+m≤ T by omega)
    have h₂ : (u:ℝ) ≤ T := by exact_mod_cast (show u≤ T by omega)
    cases terminal
    · change (I:ℝ)-T ≤ (I:ℝ)-v*u
      nlinarith only [hv.2,h₂,mul_le_mul_of_nonneg_right hv.2 (show (0:ℝ)≤ u by positivity)]
    · change (I:ℝ)-T ≤ (I:ℝ)-v*(u+m)
      nlinarith only [hv.2,h₁,mul_le_mul_of_nonneg_right hv.2 (show (0:ℝ)≤ u+m by positivity)]
  have hx0hi : x0 ≤ I := by
    cases terminal
    · change (I:ℝ)-v*u ≤ I
      nlinarith only [mul_nonneg hv.1 (show (0:ℝ)≤ u by positivity)]
    · change (I:ℝ)-v*(u+m) ≤ I
      nlinarith only [mul_nonneg hv.1 (show (0:ℝ)≤ u+m by positivity)]
  have hIB' : (B:ℝ)≤I := by exact_mod_cast hIB
  have hIN' : (I:ℝ)+B≤N := by exact_mod_cast hIN
  have hvT : v*T≤ T := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hv.2 (show (0:ℝ)≤ T by positivity)
  have hvT0 : 0≤ v*T := by positivity
  have hrr : 0≤8*(r:ℝ)^2*W := by positivity
  have hstrip : (if terminal then (T:ℝ) ≤ x0 ∧ 8*(r:ℝ)^2*W+2*W+2*T ≤ x1 ∧
            x1+W ≤ (N:ℝ)-3*T-16*(r:ℝ)^2*W
           else 8*(r:ℝ)^2*W+2*W+2*T ≤ x0 ∧
            x0+W ≤ (N:ℝ)-3*T-16*(r:ℝ)^2*W) := by
    cases terminal
    · simp only [Bool.false_eq_true,ite_false]
      constructor <;> nlinarith only [hx0lo,hx0hi,hIB',hIN',hB3',hrr,show (0:ℝ)≤ T by positivity,show (0:ℝ)≤ W by positivity]
    · simp only [ite_true]
      unfold x1
      refine ⟨?_,?_,?_⟩ <;> nlinarith only [hx0lo,hx0hi,hIB',hIN',hB3',hrr,hvT,hvT0,show (0:ℝ)≤ T by positivity,show (0:ℝ)≤ W by positivity]
  exact hwin N I hTN terminal hpad hNpad hstrip

#print axioms conditionB_common_record_loss_long_uniform
end KpzJumpAudit.FiniteLPP
