import JumpTimeShiftLoss
import JumpUniformAncestorJoint

noncomputable section
open Classical MeasureTheory Set LPP.Shape LPP.Landscape
namespace KpzJumpAudit.FiniteLPP

/-- Actual fixed-Uniform common loss on any sufficiently padded
space-time bin, at the SAME scale r as the joint window confinement.
The padding requirement is explicit rather than silently assuming
translation invariance of a truncated finite box. -/
theorem uniform_ancestor_bin_loss_compact (a₀ e₀ : ℝ) (r : ℕ)
    (HL : ∀ B : ℝ,1≤B → ∃ T₀ : ℕ, ∃ p : ℝ,0<p ∧ ∀ d∈Icc a₀ e₀,
      let μ := LPP.uniformWeights
      let b := intercept (simplex μ) d
      let K := (r:ℝ)^4
      ∀ T : ℕ,T₀≤T →
        let W := timeWidth T (μ:Measure ℝᵒᵈ) b d K
        let A := timeScale T (μ:Measure ℝᵒᵈ) b d
        ∃ M : ℕ,∀ N i : ℕ,M≤ i→i+W+M≤N →
          p≤(Measure.infinitePi (fun _ : Site N=>(μ:Measure ℝᵒᵈ))).real
            (segEvent N (middleWindowPred 0 T i W false) b d (-B*A))ᶜ) :
    ∃ T₀ : ℕ, ∃ p : ℝ,0<p ∧ p≤1/2 ∧
      ∀ d∈Icc a₀ e₀,∀ m≥T₀, let μ := LPP.uniformWeights
        let b := intercept (simplex μ) d
        let K := (r:ℝ)^4
        let w := timeWidth m (μ:Measure ℝᵒᵈ) b d K
        let A := timeScale m (μ:Measure ℝᵒᵈ) b d
        ∃ M : ℕ, ∀ N u x : ℕ,M≤x → u+(2*M+w+m)≤N → x+M+w+m≤N →
          (Measure.infinitePi (fun _ : Site N=>(μ:Measure ℝᵒᵈ))).real
            (segEvent N (middleWindowPred u m x w false) b d (-A))≤1-p := by
  let μ := LPP.uniformWeights
  let K := (r:ℝ)^4
  obtain ⟨T₀,p,hp,H⟩ := HL 2 (by norm_num)
  refine ⟨T₀,min p (1/2),lt_min hp (by norm_num),min_le_right _ _,?_⟩
  intro d hd
  dsimp only
  intro m hm
  let b := intercept (simplex μ) d
  let w := timeWidth m (μ:Measure ℝᵒᵈ) b d K
  let A := timeScale m (μ:Measure ℝᵒᵈ) b d
  obtain ⟨M,HM⟩ := H d hd m hm
  refine ⟨M,?_⟩
  intro N u a ha ht hx
  let J := 2*M+w+m
  let P : Measure (Site N→ℝᵒᵈ) := Measure.infinitePi (fun _ : Site N=>(μ:Measure ℝᵒᵈ))
  letI hd : IsProbabilityMeasure (μ:Measure ℝᵒᵈ) := inferInstanceAs (IsProbabilityMeasure μ)
  letI : IsProbabilityMeasure P := inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi (fun _ : Site N=>(μ:Measure ℝᵒᵈ))))
  change u+J≤N at ht
  change a+M+w+m≤N at hx
  have hp0 : p≤(Measure.infinitePi (fun _ : Site J=>(μ:Measure ℝᵒᵈ))).real
      (segEvent J (middleWindowPred 0 m M w false) b d (-2*A))ᶜ :=
    by
      have hJ : M+w+M≤J := by unfold J;omega
      exact HM J M le_rfl hJ
  have hp1 := @shift_start_window_loss (μ:Measure ℝᵒᵈ) hd J N 0 m M w u (a-M)
    ht (by unfold J;omega) (by unfold J;omega) (by unfold J;omega) b d (-2*A) p hp0
  rw [Nat.add_zero,Nat.sub_add_cancel ha] at hp1
  let F := segEvent N (middleWindowPred u m a w false) b d (-A)
  have hA : 0≤A := (by norm_num : (0:ℝ)≤1).trans (timeScale_ge_one m _ b d)
  have hin : F⊆segEvent N (middleWindowPred u m a w false) b d (-2*A) := by
    rintro ω ⟨s,hs,hS⟩
    exact ⟨s,hs,by linarith⟩
  have hcomp := (min_le_left p (1/2:ℝ)).trans (hp1.trans (measureReal_mono (μ:=P) (Set.compl_subset_compl.mpr hin)))
  have hmeasure : MeasurableSet F := segEvent_measurable _ _ _ _ _
  change min p (1/2)≤P.real Fᶜ at hcomp
  rw [measureReal_compl hmeasure,probReal_univ] at hcomp
  change P.real F≤1-min p (1/2)
  linarith

#print axioms uniform_ancestor_bin_loss_compact
end KpzJumpAudit.FiniteLPP
