import JumpInsertionTranslateLaw

noncomputable section
open Classical MeasureTheory Set Filter Topology ProbabilityTheory LPP LPP.Shape LPP.Directional LPP.Landscape LPP.LowerTail
namespace KpzJumpAudit

/-- Actual fixed-law diagonal spatial variance increase, both vertical
and horizontal insertion terms, in the notation of Appendix (16.1). -/
theorem uniform_diagonal_variance_increase (v : ℝ) (hv : v∈Ioo (0:ℝ) 1) :
    ∃ B : BusemannField, Measurable B ∧ BusemannLimit uniformWeights v B ∧
      let p := label uniformWeights (deriv (simplex uniformWeights) v)
      let q := price uniformWeights p
      ∀ k : ℕ,0<k →
        (∫ t,(max 0 (t-p))^2 ∂uniformWeights)+(∫ t,(max 0 (t-q))^2 ∂uniformWeights)≤
          horizontalVariance uniformWeights B (k+1)-horizontalVariance uniformWeights B k := by
  have hv' : 1-v∈Ioo (0:ℝ) 1 := ⟨by linarith [hv.2],by linarith [hv.1]⟩
  obtain ⟨B,hM,hB,H⟩ := uniform_vertical_variance_actual v hv
  obtain ⟨B',hM',hB',H'⟩ := uniform_vertical_variance_actual (1-v) hv'
  refine ⟨B,hM,hB,?_⟩
  dsimp only
  intro k hk
  let p := label uniformWeights (deriv (simplex uniformWeights) v)
  let q := price uniformWeights p
  let V (f : BusemannField) (x : Site) := variance (fun ω=>f ω 0 x) (iid uniformWeights)
  have hswap (a : Site) : V B' a = V B (-a.swap) := by
    have H := uniform_Busemann_transpose_variance v hv B B' hM hB hB' 0 a.swap
    change variance (fun ω=>B ω 0 a.swap) (iid uniformWeights)=
      variance (fun ω=>B' ω (0:Site).swap a.swap.swap) (iid uniformWeights) at H
    simp only [Prod.swap_swap] at H
    have h0 : (0:Site).swap=0 := rfl
    rw [h0] at H
    exact H.symm.trans (uniform_Busemann_variance_neg_displacement v hv B hM hB a.swap).symm
  have hu : (0:ℤ)<k := by exact_mod_cast hk
  have a1 := H (k:ℤ) (k:ℤ) hu hu
  have a2 := H' ((k:ℤ)+1) (k:ℤ) (by omega) hu
  change (∫ t,(max 0 (t-q))^2 ∂uniformWeights)≤
    V B (rightSource (k:ℤ) (k:ℤ)+down)-V B (rightSource (k:ℤ) (k:ℤ)) at a1
  change (∫ t,(max 0 (t-price uniformWeights (label uniformWeights (deriv (simplex uniformWeights) (1-v)))))^2 ∂uniformWeights)≤
    V B' (rightSource ((k:ℤ)+1) (k:ℤ)+down)-V B' (rightSource ((k:ℤ)+1) (k:ℤ)) at a2
  have hp := (uniform_direction_prices_reflect v hv).2
  rw [hp,hswap,hswap] at a2
  have h0 : rightSource (k:ℤ) (k:ℤ)=((k:ℤ),-(k:ℤ)) := rfl
  have h1 : rightSource (k:ℤ) (k:ℤ)+down=((k:ℤ),-((k:ℤ)+1)) := by ext <;> simp [rightSource,down] <;> omega
  have h2 : -((rightSource ((k:ℤ)+1) (k:ℤ)).swap)=((k:ℤ),-((k:ℤ)+1)) := by ext <;> simp [rightSource,down]
  have h3 : -((rightSource ((k:ℤ)+1) (k:ℤ)+down).swap)=((k:ℤ)+1,-((k:ℤ)+1)) := by
    ext <;> simp [rightSource,down] <;> omega
  rw [h1,h0] at a1
  rw [h2,h3] at a2
  unfold horizontalVariance
  simp only [Nat.cast_add,Nat.cast_one]
  change (∫ t,(max 0 (t-p))^2 ∂uniformWeights)+(∫ t,(max 0 (t-q))^2 ∂uniformWeights)≤
    V B ((k:ℤ)+1,-((k:ℤ)+1))-V B (k,-(k:ℤ))
  linarith

#print axioms uniform_diagonal_variance_increase
end KpzJumpAudit
