import JumpBinMoment

noncomputable section
open MeasureTheory Set LPP.Shape
namespace KpzJumpAudit.FiniteLPP

theorem binWeight_integrable (N : ℕ) (P : Segment N → Prop) (b d θ A : ℝ)
    (μ : Measure ℝᵒᵈ) [IsProbabilityMeasure μ] (hθ : 0≤θ) (hA : 0<A)
    (hμ : ∀ᵐ w ∂μ,0≤OrderDual.ofDual w ∧ OrderDual.ofDual w≤1) :
    Integrable (binWeight N P b d θ A) (Measure.infinitePi (fun _ : Site N => μ)) := by
  classical
  refine Integrable.of_bound (binWeight_measurable N P b d θ A).aestronglyMeasurable
    (Real.exp (θ*((N:ℝ)*(1+|b|+|d|)/A))) ?_
  filter_upwards [bounded_weights_ae N μ hμ] with ω hω
  rw [Real.norm_eq_abs,abs_of_nonneg (binWeight_nonneg N P b d θ A ω)]
  unfold binWeight
  apply Finset.sup'_le
  intro a _
  cases a with
  | none => positivity
  | some a =>
    by_cases ha : P a
    · simp only [if_pos ha,Real.exp_le_exp]
      apply mul_le_mul_of_nonneg_left _ hθ
      apply div_le_div_of_nonneg_right _ hA.le
      have hB := endpoint_abs_bound (⟨Seg.disp a,by have := Seg.dispBound a;omega⟩ : Fin (Seg.len a+1))
        (Seg.env a ω) b d (fun v => hω _)
      have hN : (Seg.len a:ℝ)≤N := by exact_mod_cast (show Seg.len a≤N by have := Seg.spaceBound a;omega)
      exact (le_abs_self _).trans (hB.trans (mul_le_mul_of_nonneg_right hN (by positivity)))
    · simp only [if_neg ha]; positivity

theorem binEnvelope_exp_integrable (N : ℕ) (P : Segment N → Prop) (b d θ A κ W c : ℝ)
    (μ : Measure ℝᵒᵈ) [IsProbabilityMeasure μ] (hθ : 0≤θ) (hA : 0<A) (hκ : 0≤κ) (hW : 0<W)
    (hμ : ∀ᵐ w ∂μ,0≤OrderDual.ofDual w ∧ OrderDual.ofDual w≤1) :
    Integrable (fun ω => Real.exp (θ*binEnvelope N P b d A κ W c ω))
      (Measure.infinitePi (fun _ : Site N => μ)) := by
  classical
  let B := (N:ℝ)*(1+|b|+|d|)/A+κ*((N:ℝ)+|c|)/W
  refine Integrable.of_bound (measurable_const.mul (binEnvelope_measurable N P b d A κ W c)).exp.aestronglyMeasurable
    (Real.exp (θ*B)) ?_
  filter_upwards [bounded_weights_ae N μ hμ] with ω hω
  rw [Real.norm_eq_abs,abs_of_nonneg (Real.exp_pos _).le,Real.exp_le_exp]
  apply mul_le_mul_of_nonneg_left _ hθ
  unfold binEnvelope
  apply Finset.sup'_le
  intro a _
  cases a with
  | none => unfold B; positivity
  | some a =>
    by_cases ha : P a
    · simp only [if_pos ha]
      apply add_le_add
      · apply div_le_div_of_nonneg_right _ hA.le
        have hB := endpoint_abs_bound (⟨Seg.disp a,by have := Seg.dispBound a;omega⟩ : Fin (Seg.len a+1))
          (Seg.env a ω) b d (fun v => hω _)
        have hN : (Seg.len a:ℝ)≤N := by exact_mod_cast (show Seg.len a≤N by have := Seg.spaceBound a;omega)
        exact (le_abs_self _).trans (hB.trans (mul_le_mul_of_nonneg_right hN (by positivity)))
      · apply div_le_div_of_nonneg_right _ hW.le
        apply mul_le_mul_of_nonneg_left _ hκ
        have hN : (Seg.disp a:ℝ)≤N := by exact_mod_cast
          (show Seg.disp a≤N by have := Seg.spaceBound a;have := Seg.dispBound a;omega)
        exact (abs_sub _ _).trans (by rw [abs_of_nonneg (by positivity : 0≤(Seg.disp a:ℝ))]; linarith)
    · simp only [if_neg ha]; unfold B; positivity

/-- Two equal-width bins at consecutive cuts imply the scaled
moving-coordinate displacement lower bound |i-j|-1. -/
theorem bin_displacement (W x y c s : ℝ) (i j : ℤ) (hW : 0<W)
    (hx : s+(i:ℝ)*W≤x ∧ x≤s+((i:ℝ)+1)*W)
    (hy : s+c+(j:ℝ)*W≤y ∧ y≤s+c+((j:ℝ)+1)*W) :
    |(i:ℝ)-(j:ℝ)|-1≤|y-x-c|/W := by
  apply (le_div_iff₀ hW).mpr
  have H := le_abs_self (y-x-c)
  have H' := neg_le_abs (y-x-c)
  by_cases hij : (i:ℝ)≤j
  · rw [abs_of_nonpos (sub_nonpos.mpr hij)]
    nlinarith only [hx.2,hy.1,H]
  · rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge hij))]
    nlinarith only [hx.1,hy.2,H']

end KpzJumpAudit.FiniteLPP

namespace KpzJumpAudit.FiniteLPP

def fullBinPair (T : ℕ) (W c s : ℝ) (i j : ℤ) {N : ℕ} (a : Segment N) : Prop :=
  Seg.startTime a=0 ∧ Seg.len a=T ∧
    s+(i:ℝ)*W≤(Seg.startPos a:ℝ) ∧ (Seg.startPos a:ℝ)≤s+((i:ℝ)+1)*W ∧
    s+c+(j:ℝ)*W≤(Seg.endPos a:ℝ) ∧ (Seg.endPos a:ℝ)≤s+c+((j:ℝ)+1)*W

/-- Genuine exponential transition-moment estimate of §13.2.
The only input is the actual ConditionB strip theorem, not a guessed
fluctuation exponent or an assumed shape comparison. -/
theorem conditionB_bin_exp_decay (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : LPP.ConditionB μ) (d : ℝ) :
    ∃ r : ℕ,10≤r ∧ ∃ θ δ C : ℝ, 0<θ ∧ 0<δ ∧ 1≤C ∧
      let b := LPP.Landscape.intercept (simplex μ) d
      let K := (r:ℝ)^4
      ∀ N T : ℕ, 0<T → ∀ s : ℝ, ∀ i j : ℤ,
        let W := (timeWidth T (μ : Measure ℝᵒᵈ) b d K:ℝ)
        let A := timeScale T (μ : Measure ℝᵒᵈ) b d
        let c := (preferredPos T (μ : Measure ℝᵒᵈ) b d:ℝ)
        8*(r:ℝ)^2*W+2*W+2*T≤s+(i:ℝ)*W →
        s+(i:ℝ)*W+W≤(N:ℝ)-3*T-16*(r:ℝ)^2*W →
        (∫ ω,binWeight N (fullBinPair T W c s i j) b d θ A ω
          ∂Measure.infinitePi (fun _ : Site N => (μ : Measure ℝᵒᵈ))) ≤
          C*decay (2*δ) i j := by
  letI hd : IsProbabilityMeasure (μ : Measure ℝᵒᵈ) := inferInstanceAs (IsProbabilityMeasure μ)
  obtain ⟨r,hr,hκ,hrate,hstrip⟩ := conditionB_startStrip_exponential μ hμ d
  let b := LPP.Landscape.intercept (simplex μ) d
  let K := (r:ℝ)^4
  let η := (r:ℝ)^5
  let κ := η/(16*(8*(r:ℝ)^2+1))
  let rate := Real.log 100/(3*η)
  change 0<κ at hκ
  change 0<rate at hrate
  obtain ⟨C0,hC0,hmoment⟩ := half_rate_moment rate 300 hrate (by norm_num)
  let θ := rate/2
  let δ := θ*κ/2
  let C := C0*Real.exp (θ*κ)
  have hθ : 0<θ := by unfold θ; positivity
  have hδ : 0<δ := by unfold δ; positivity
  have hC : 1≤C := by
    unfold C
    exact one_le_mul_of_one_le_of_one_le hC0 (Real.one_le_exp (by positivity))
  refine ⟨r,hr,θ,δ,C,hθ,hδ,hC,?_⟩
  dsimp only
  intro N T hT s i j
  let W := (timeWidth T (μ : Measure ℝᵒᵈ) b d K:ℝ)
  let A := timeScale T (μ : Measure ℝᵒᵈ) b d
  let c := (preferredPos T (μ : Measure ℝᵒᵈ) b d:ℝ)
  intro hlo hhi
  let P : Segment N → Prop := fullBinPair T W c s i j
  let M := Measure.infinitePi (fun _ : Site N => (μ : Measure ℝᵒᵈ))
  let X := binEnvelope N P b d A κ W c
  have hμ' : ∀ᵐ w ∂(μ : Measure ℝᵒᵈ),0≤OrderDual.ofDual w ∧ OrderDual.ofDual w≤1 := by
    change ∀ᵐ w ∂μ,w∈Icc (0:ℝ) 1
    rw [←hμ.support];exact Measure.support_mem_ae
  have hK : 1≤K := one_le_pow₀ (by exact_mod_cast (show 1≤r by omega))
  have hWn := @timeWidth_pos T (μ : Measure ℝᵒᵈ) hd hμ' b d K hK
  have hW : 0<W := by unfold W; exact_mod_cast (show 0<timeWidth T (μ : Measure ℝᵒᵈ) b d K by omega)
  have hA : 0<A := (by norm_num : (0:ℝ)<1).trans_le (timeScale_ge_one T _ b d)
  have hi : Integrable (fun ω => Real.exp (θ*X ω)) M :=
    @binEnvelope_exp_integrable N P b d θ A κ W c (μ : Measure ℝᵒᵈ) hd hθ.le hA hκ.le hW hμ'
  have ht (z : ℝ) (hz : 1≤z) : M.real {ω | z<X ω}≤300*Real.exp (-rate*z) := by
    have hs := binEnvelope_tail_subset N T (μ : Measure ℝᵒᵈ) b d K κ (s+(i:ℝ)*W) z
      (by linarith) hT P (by
        intro a ha
        obtain ⟨h0,h1,h2,h3,_,_⟩ := ha
        exact ⟨h0,h1,h2,by linarith only [h3]⟩)
    exact (measureReal_mono hs).trans (hstrip N T hT (s+(i:ℝ)*W) z hz hlo hhi)
  have hb := hmoment M X hi ht
  let D := |(i:ℝ)-(j:ℝ)|-1
  have hP : ∀ a,P a → D≤|(Seg.disp a:ℝ)-c|/W := by
    intro a ha
    obtain ⟨_,_,h1,h2,h3,h4⟩ := ha
    have hh := bin_displacement W (Seg.startPos a:ℝ) (Seg.endPos a:ℝ) c s i j hW ⟨h1,h2⟩ ⟨h3,h4⟩
    change D≤_ at hh
    convert hh using 2
    unfold Seg.endPos
    push_cast
    ring
  have hiB : Integrable (binWeight N P b d θ A) M :=
    @binWeight_integrable N P b d θ A (μ : Measure ℝᵒᵈ) hd hθ.le hA hμ'
  have hbound := integral_mono hiB (hi.mul_const (Real.exp (-θ*κ*D)))
    (binWeight_penalty N P b d θ A κ W c D hθ.le hκ.le hW hP)
  change (∫ x,binWeight N P b d θ A x ∂M)≤(∫ x,Real.exp (θ*X x)*Real.exp (-θ*κ*D) ∂M) at hbound
  rw [integral_mul_const] at hbound
  change (∫ x,Real.exp (θ*X x) ∂M)≤C0 at hb
  have h1 := hbound.trans (mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le)
  change (∫ ω,binWeight N P b d θ A ω ∂M)≤C*decay (2*δ) i j
  apply h1.trans_eq
  unfold C decay δ D
  rw [mul_assoc C0,← Real.exp_add]
  congr 2
  ring

#print axioms conditionB_bin_exp_decay
end KpzJumpAudit.FiniteLPP
