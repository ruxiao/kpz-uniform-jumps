import JumpCompactAttachment
import JumpCompactStationaryPositivePart
import JumpStationaryPositivePart
import JumpActualTwoEnds

noncomputable section
open Classical MeasureTheory Set LPP.Shape LPP.Stationary LPP.Directional LPP.Landscape
namespace KpzJumpAudit.FiniteLPP

/-- The missing comparison in §16 is now at the actual finite time-band
width and actual time scale, for each fixed interior Uniform direction. -/
theorem uniform_timeWidth_upper_from_attachment_compact (p₀ p₁ : ℝ)
    (hp₀ : (∫ t,t ∂LPP.uniformWeights)<p₀) (hp₁ : p₀≤p₁)
    (r : ℕ) (C : ℝ) (hC : 0<C)
    (HC : ∀ v∈Ioo (0:ℝ) 1,label LPP.uniformWeights (deriv (simplex LPP.uniformWeights) v)∈Icc p₀ p₁ → ∀ T : ℕ,0<T → ∀ j : ℕ,
      let d := deriv (simplex LPP.uniformWeights) v
      let b := intercept (simplex LPP.uniformWeights) d
      let K := (r:ℝ)^4
      let A := timeScale T (LPP.uniformWeights:Measure ℝᵒᵈ) b d
      j∈timeBand T (LPP.uniformWeights:Measure ℝᵒᵈ) b d K →
      ∃ y : Fin (T+1), y.val=j ∧ endpointNegMean T y (LPP.uniformWeights:Measure ℝᵒᵈ) b d≤C*A) :
    ∃ C : ℝ,0<C ∧ ∀ v∈Ioo (0:ℝ) 1,label LPP.uniformWeights (deriv (simplex LPP.uniformWeights) v)∈Icc p₀ p₁ → ∀ T : ℕ,0<T →
      let d := deriv (simplex LPP.uniformWeights) v
      let b := intercept (simplex LPP.uniformWeights) d
      let K := (r:ℝ)^4
      let A := timeScale T (LPP.uniformWeights:Measure ℝᵒᵈ) b d
      let W := timeWidth T (LPP.uniformWeights:Measure ℝᵒᵈ) b d K
      (W:ℝ)≤C*A^2 := by
  let μ := LPP.uniformWeights
  have hμ := LPP.uniform_conditionB
  obtain ⟨c,hc,Hc⟩ := KpzJumpAudit.uniform_stationary_positive_part_compact hp₀ hp₁
  obtain ⟨M,hM,HM⟩ := KpzJumpAudit.width_from_stationary_test c C 1 hc hC.le zero_lt_one
  obtain ⟨B,hB,H⟩ := directional_field hμ hp₀ hp₁
  refine ⟨M,hM,?_⟩
  intro v hv hpI T hT
  let d := deriv (simplex μ) v
  let b := intercept (simplex μ) d
  let p := label μ d
  have hq : price μ p=b := price_label hμ d
  have hd : p-b=d := by unfold p b; rw [←price_label hμ d];exact slope_label hμ d
  obtain ⟨ν,F,hν,hh,hi,he,hs,hcl,hrep,hMax⟩ := H p hpI
  specialize Hc v hv hpI
  specialize HC v hv hpI
  dsimp only
  let K := (r:ℝ)^4
  let A := timeScale T (μ:Measure ℝᵒᵈ) b d
  let D := timeBand T (μ:Measure ℝᵒᵈ) b d K
  let W := D.card
  change (W:ℝ)≤M*A^2
  apply HM W A (timeScale_ge_one T _ b d)
  intro hW
  have hne : D.Nonempty := Finset.card_pos.mp (by change 0<W;omega)
  let l := D.min' hne
  let s := D.max' hne
  have hl : l∈D := Finset.min'_mem D hne
  have hs : s∈D := Finset.max'_mem D hne
  have hls : l≤s := Finset.min'_le D s hs
  have hcard : W≤s-l+1 := by
    have hh : D⊆Finset.Icc l s := fun j hj=>Finset.mem_Icc.mpr ⟨Finset.min'_le _ _ hj,Finset.le_max' _ _ hj⟩
    have H := Finset.card_le_card hh
    rw [Nat.card_Icc] at H
    change W≤s+1-l at H
    omega
  obtain ⟨yl,hyl,hL⟩ := HC T hT l hl
  obtain ⟨yr,hyr,hR⟩ := HC T hT s hs
  have hdist : 2≤s-l := by omega
  have Hpos := Hc ν F hν hrep (reflectedAt 0 (T-l)) (s-l) hdist
  change c*Real.sqrt (s-l:ℕ) ≤ ∫ w,max 0 (centered p (price μ p) (reflectedAt 0 (T-l)) _ w) ∂(ν:Measure State) at Hpos
  have hlT := yl.isLt
  have hsT := yr.isLt
  have hxy : reflectedAt 0 (T-l)+((s-l:ℕ):ℤ)•((1,-1):LPP.Site)=reflectedAt 0 (T-s) := by
    ext <;> simp [reflectedAt] <;> omega
  rw [hxy,hq] at Hpos
  have he' (x y : LPP.Site) : (∫ s,increment s x y ∂(ν:Measure State))=p*(y-x).1+b*(y-x).2 := by
    have h := he x y
    change _=p*(y-x).1+price μ p*(y-x).2 at h
    rw [hq] at h
    exact h
  have htest := stationary_two_ends μ hμ hν p b hi he' T yl yr (by omega)
  rw [hyl,hyr,hd] at htest
  have hbound := Hpos.trans htest
  have hsq : Real.sqrt ((W:ℝ)-1)≤Real.sqrt (s-l:ℕ) := by
    apply Real.sqrt_le_sqrt
    have hh : (W:ℝ)≤((s-l:ℕ):ℝ)+1 := by exact_mod_cast hcard
    linarith
  have hlow := (mul_le_mul_of_nonneg_left hsq hc.le).trans hbound
  change endpointNegMean T yl (μ:Measure ℝᵒᵈ) b d≤C*A at hL
  change endpointNegMean T yr (μ:Measure ℝᵒᵈ) b d≤C*A at hR
  linarith only [hlow,hL,hR]

#print axioms uniform_timeWidth_upper_from_attachment_compact
end KpzJumpAudit.FiniteLPP
