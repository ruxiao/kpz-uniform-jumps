import JumpMiddlePadded

noncomputable section
open MeasureTheory Set
namespace KpzJumpAudit.FiniteLPP

/-- Final covering step of the record loss: a k W-site initial or
terminal interval has common loss probability at least α^k, without
requiring the width-W events to be independent. -/
theorem middle_long_window_loss (N u m i W k : ℕ) (terminal : Bool)
    (μ : Measure ℝᵒᵈ) [IsProbabilityMeasure μ] (b d H α : ℝ) (hα : 0 ≤ α) (hW : 0 < W)
    (hsingle : ∀ j : Fin k, α ≤ (Measure.infinitePi (fun _ : Site N => μ)).real
      (segEvent N (middleWindowPred u m (i+j.val*W) W terminal) b d H)ᶜ) :
    α^k ≤ (Measure.infinitePi (fun _ : Site N => μ)).real
      (segEvent N (middleWindowPred u m i (k*W) terminal) b d H)ᶜ := by
  let P := Measure.infinitePi (fun _ : Site N => μ)
  let F := fun j : Fin k => middleWindowPred (N:=N) u m (i+j.val*W) W terminal
  let E := fun j : Fin k => (segEvent N (F j) b d H)ᶜ
  have hprod : α^k ≤ ∏ j : Fin k,P.real (E j) := by
    have HH := Finset.prod_le_prod₀ (s := (Finset.univ : Finset (Fin k)))
      (fun j _ => hα) (fun j _ => hsingle j)
    simpa using HH
  have hh := common_loss_harris (Finset.univ : Finset (Fin k)) μ F b d H
  have hsub : (⋂ j∈(Finset.univ : Finset (Fin k)),E j)⊆
    (segEvent N (middleWindowPred u m i (k*W) terminal) b d H)ᶜ := by
    intro ω hω hw
    obtain ⟨a,ha,hscore⟩ := hw
    let x := if terminal then Seg.endPos a else Seg.startPos a
    have hx : i ≤ x ∧ x < i+k*W := by
      cases terminal <;> exact ha.2.2
    obtain ⟨j,hj⟩ := nat_block_cover x i W k hW hx.1 hx.2
    have hF : F j a := by
      refine ⟨ha.1,ha.2.1,?_⟩
      cases terminal <;> exact hj
    exact (mem_iInter.mp (mem_iInter.mp hω j) (Finset.mem_univ _)) ⟨a,hF,hscore⟩
  exact hprod.trans (hh.trans (measureReal_mono (μ:=P) hsub))

#print axioms middle_long_window_loss
end KpzJumpAudit.FiniteLPP
