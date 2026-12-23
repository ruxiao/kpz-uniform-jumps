import JumpBinDecay
import JumpSharedStrip

noncomputable section
open MeasureTheory Set LPP.Shape
namespace KpzJumpAudit.FiniteLPP

theorem conditionB_bin_exp_decay_uniform (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : LPP.ConditionB μ) (S : Set ℝ) (r : ℕ) (hr : 10≤r)
    (hshared : ∀ d∈S,SharedStripBound μ d r) :
    ∃ θ δ C : ℝ, 0<θ ∧ 0<δ ∧ 1≤C ∧ ∀ d∈S,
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
  let K := (r:ℝ)^4
  let η := (r:ℝ)^5
  let κ := η/(16*(8*(r:ℝ)^2+1))
  let rate := Real.log 100/(3*η)
  have hr0 : (0:ℝ)<r := by exact_mod_cast (show 0<r by omega)
  have hκ : 0<κ := by unfold κ η;positivity
  have hrate : 0<rate := by unfold rate η;positivity
  obtain ⟨C0,hC0,hmoment⟩ := half_rate_moment rate 300 hrate (by norm_num)
  let θ := rate/2
  let δ := θ*κ/2
  let C := C0*Real.exp (θ*κ)
  have hθ : 0<θ := by unfold θ; positivity
  have hδ : 0<δ := by unfold δ; positivity
  have hC : 1≤C := by
    unfold C
    exact one_le_mul_of_one_le_of_one_le hC0 (Real.one_le_exp (by positivity))
  refine ⟨θ,δ,C,hθ,hδ,hC,?_⟩
  intro d hdS
  obtain ⟨_,_,_,hstrip,_⟩ := hshared d hdS
  let b := LPP.Landscape.intercept (simplex μ) d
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

#print axioms conditionB_bin_exp_decay_uniform
end KpzJumpAudit.FiniteLPP
