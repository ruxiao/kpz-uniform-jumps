import JumpUniformP2AllTime
import JumpP2FullShared

noncomputable section
open MeasureTheory Set LPP.Shape LPP.Landscape
namespace KpzJumpAudit.FiniteLPP

/-- The record-ratio premise (14.1) is now automatic at every time for
the same true Uniform scales. P2's loss interval exists for each large T. -/
theorem uniform_P2_all_shared (v : ℝ) (hv : v∈Ioo (0:ℝ) 1) (r : ℕ)
    (hs : SharedStripBound LPP.uniformWeights (deriv (simplex LPP.uniformWeights) v) r) :
    ∃ T₀ : ℕ, ∃ α : ℝ,0<α ∧
      let μ := LPP.uniformWeights
      let d := deriv (simplex μ) v
      let b := intercept (simplex μ) d
      let K := (r:ℝ)^4
      ∀ T : ℕ,T₀≤T →
        let W := timeWidth T (μ:Measure ℝᵒᵈ) b d K
        let A := timeScale T (μ:Measure ℝᵒᵈ) b d
        ∃ u m B : ℕ,0<u ∧ 0<m ∧ u+m+u≤T ∧
          ∀ (k N i : ℕ), B ≤ i → i+k*W+B ≤ N → ∀ terminal : Bool,
          α^k ≤ (Measure.infinitePi (fun _ : Site N => (μ:Measure ℝᵒᵈ))).real
            (segEvent N (middleWindowPred u m i (k*W) terminal) b d (-A/8))ᶜ := by
  let μ := LPP.uniformWeights
  let d := deriv (simplex μ) v
  let b := intercept (simplex μ) d
  let d' := deriv (simplex LPP.uniformWeights) v
  obtain ⟨C₁,hC₁,H₁⟩ := uniform_time_le_width_scale_sq_shared d' r hs
  obtain ⟨C₂,hC₂,H₂⟩ := conditionB_scale_sq_le_width_shared LPP.uniformWeights LPP.uniform_conditionB d' r hs
  obtain ⟨C₃,hC₃,H₃⟩ := uniform_timeWidth_upper_shared v hv r hs
  obtain ⟨L,U,hL,hU,H₀⟩ := conditionB_shape_width_comparison_shared LPP.uniformWeights LPP.uniform_conditionB d' r hs
  have H (T : ℕ) (hT : 0<T) := And.intro (H₁ T) (And.intro (H₂ T) (And.intro (H₃ T hT) (H₀ T hT)))
  let K := (r:ℝ)^4
  let A := fun T => timeScale T (μ:Measure ℝᵒᵈ) b d
  let W := fun T => (timeWidth T (μ:Measure ℝᵒᵈ) b d K:ℝ)
  let a₀ := 1/(C₂*C₃)
  have ha₀ : 0<a₀ := by unfold a₀;positivity
  obtain ⟨A₀,α,hα,HP⟩ := conditionB_common_record_loss_long_shared μ LPP.uniform_conditionB d a₀ ha₀ r hs
  let Q := max 1 A₀
  let T₀ : ℕ := ⌈C₁*C₃*Q^4⌉₊+1
  refine ⟨T₀,α,hα,?_⟩
  dsimp only
  intro T hT
  have hTpos : 0<T := by unfold T₀ at hT;omega
  have hA : 0<A T := (by norm_num : (0:ℝ)<1).trans_le (timeScale_ge_one T _ b d)
  obtain ⟨h1,h2,h3,_,_⟩ := H T hTpos
  change (T:ℝ)≤C₁*W T*(A T)^2 at h1
  change (A T)^2≤C₂*W T at h2
  change W T≤C₃*(A T)^2 at h3
  have hW : 0<W T := pos_of_mul_pos_right ((sq_pos_of_pos hA).trans_le h2) hC₂.le
  have hpow : (T:ℝ)≤C₁*C₃*(A T)^4 := by
    have h4 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hC₁.le) (sq_nonneg (A T))
    nlinarith only [h1,h4]
  have hTQ : C₁*C₃*Q^4<(T:ℝ) := by
    have hce := Nat.le_ceil (C₁*C₃*Q^4)
    have hT' : ((T₀:ℕ):ℝ)≤T := by exact_mod_cast hT
    unfold T₀ at hT'
    push_cast at hT'
    linarith
  have hQA : Q≤A T := by
    by_contra! h
    have h4 := pow_lt_pow_left₀ h hA.le (by norm_num : (4:ℕ)≠0)
    have h5 := mul_lt_mul_of_pos_left h4 (show 0<C₁*C₃ by positivity)
    linarith only [h5,hpow,hTQ]
  have hA₀ : A₀≤A T := (le_max_right _ _).trans hQA
  have hratio (h : ℕ) (hHT : h≤T) (hh : 0<h) :
      W h/W T≥a₀*(A h/A T)^2 := by
    obtain ⟨_,hh2,_,_,_⟩ := H h hh
    change (A h)^2≤C₂*W h at hh2
    have hWh : 0≤W h := by unfold W;positivity
    have hAa : 0<(A T)^2 := sq_pos_of_pos hA
    have H1 := mul_le_mul_of_nonneg_right hh2 hW.le
    have H2 := mul_le_mul_of_nonneg_left h3 (sq_nonneg (A h))
    have H3 := mul_le_mul_of_nonneg_right hh2 (show 0≤C₃*(A T)^2 by positivity)
    have hex : (A h)^2*W T ≤ W h*(C₂*C₃*(A T)^2) := by nlinarith only [H2,H3]
    unfold a₀
    rw [div_pow]
    apply (le_div_iff₀ hW).2
    apply (mul_le_mul_iff_left₀ (show 0<C₂*C₃*(A T)^2 by positivity)).mp
    convert hex using 1 <;> field_simp <;> ring
  exact HP T hA₀ hratio

#print axioms uniform_P2_all_shared
end KpzJumpAudit.FiniteLPP
