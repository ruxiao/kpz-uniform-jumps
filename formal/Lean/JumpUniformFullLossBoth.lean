import JumpFullLossReverse

noncomputable section
open Classical MeasureTheory Set LPP.Shape LPP.Landscape
namespace KpzJumpAudit.FiniteLPP

/-- Fixed-law full §16.3 for both prescribed ends. A single r and
positive lower bound work for every sufficiently large T, with
deterministic padding depending on T, not on the environment. -/
theorem uniform_full_time_loss_both (v : ℝ) (hv : v∈Ioo (0:ℝ) 1) :
    ∃ r : ℕ, SharedStripBound LPP.uniformWeights (deriv (simplex LPP.uniformWeights) v) r ∧
    let μ := LPP.uniformWeights
    let d := deriv (simplex μ) v
    let b := intercept (simplex μ) d
    let K := (r:ℝ)^4
    ∀ B : ℝ,1≤B → ∃ T₀ : ℕ, ∃ p : ℝ,0<p ∧
      ∀ T : ℕ,T₀≤T →
        let W := timeWidth T (μ:Measure ℝᵒᵈ) b d K
        let A := timeScale T (μ:Measure ℝᵒᵈ) b d
        ∃ M : ℕ, ∀ N i : ℕ, M≤ i → i+W+M≤N → ∀ terminal : Bool,
          p≤(Measure.infinitePi (fun _ : Site N=>(μ:Measure ℝᵒᵈ))).real
            (segEvent N (middleWindowPred 0 T i W terminal) b d (-B*A))ᶜ := by
  let μ := LPP.uniformWeights
  let ν : Measure ℝᵒᵈ := μ
  letI : IsProbabilityMeasure ν := inferInstanceAs (IsProbabilityMeasure μ)
  let d := deriv (simplex μ) v
  let b := intercept (simplex μ) d
  obtain ⟨r,hs,H⟩ := uniform_full_time_loss v hv
  let K := (r:ℝ)^4
  have hμ : ∀ᵐ w ∂ν,0≤OrderDual.ofDual w ∧ OrderDual.ofDual w≤1 := by
    change ∀ᵐ w ∂μ,w∈Icc (0:ℝ) 1
    rw [← LPP.uniform_conditionB.support];exact Measure.support_mem_ae
  have hK : 1≤K := one_le_pow₀ (by exact_mod_cast (show 1≤r by have := hs.1;omega))
  refine ⟨r,hs,?_⟩
  try dsimp only
  intro B hB
  obtain ⟨T₀,p,hp,H₀⟩ := H (B+1) (by linarith)
  refine ⟨T₀,p,hp,?_⟩
  try dsimp only
  intro T hT
  let W := timeWidth T ν b d K
  let A := timeScale T ν b d
  let P N := Measure.infinitePi (fun _ : Site N=>ν)
  have hA : 1≤A := timeScale_ge_one T ν b d
  have hW : 0<W := timeWidth_pos T ν hμ b d K hK
  obtain ⟨M,H₁⟩ := H₀ T hT
  change ∀ N i : ℕ, M≤ i → i+W+M≤N →
    p≤(P N).real (segEvent N (middleWindowPred 0 T i W false) b d (-(B+1)*A))ᶜ at H₁
  refine ⟨M+T+1,?_⟩
  intro N i hi hN terminal
  change i+W+(M+T+1)≤N at hN
  cases terminal
  · have h := H₁ N i (by omega) (by omega)
    have hsub : (segEvent N (middleWindowPred 0 T i W false) b d (-(B+1)*A))ᶜ ⊆
      (segEvent N (middleWindowPred 0 T i W false) b d (-B*A))ᶜ := by
      rintro ω hgood ⟨a,ha,hscore⟩
      apply hgood
      exact ⟨a,ha,by nlinarith only [hA,hscore]⟩
    exact h.trans (measureReal_mono (μ:=P N) hsub)
  · apply terminal_loss_from_start (by omega) hW (by omega) (by omega) ν hμ b d A B p hA
    exact H₁ N (N-(i+W-1)) (by omega) (by omega)

#print axioms uniform_full_time_loss_both
end KpzJumpAudit.FiniteLPP
