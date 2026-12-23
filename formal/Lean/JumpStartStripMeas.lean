import JumpTerminalStrip
import JumpFarUnion

noncomputable section
open MeasureTheory Set
namespace KpzJumpAudit.FiniteLPP

theorem normalizedStartStrip_lower (N T : ℕ) (μ : Measure ℝᵒᵈ)
    (b d K κ x0 z : ℝ) : IsLowerSet (normalizedStartStrip N T μ b d K κ x0 z) := by
  intro ω ω' hω h
  obtain ⟨a,p,t,u,ht,hu,hT,hx,hy,hs⟩ := h
  refine ⟨a,p,t,u,ht,hu,hT,hx,hy,?_⟩
  have hA : 0≤timeScale T μ b d := (by norm_num : (0:ℝ)≤1).trans (timeScale_ge_one T μ b d)
  have hsc := prefixScore_antitone p b d (Seg.len a) le_rfl (fun v =>
      hω (translateSite N (Seg.startTime a) (Seg.startPos a) (Seg.len a) (Seg.timeBound a) (Seg.spaceBound a) v))
  rw [prefix_zero,sub_zero] at hs ⊢
  exact hs.trans_le (add_le_add (div_le_div_of_nonneg_right hsc hA) le_rfl)

#print axioms normalizedStartStrip_lower
end KpzJumpAudit.FiniteLPP
