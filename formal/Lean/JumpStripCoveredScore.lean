import JumpStripLossAssociation

noncomputable section
open Classical MeasureTheory Set
namespace KpzJumpAudit.FiniteLPP

/-- All segments from within the covered corridor, of every possible
duration and every terminal before T, have optimal score ≤z A_T. -/
theorem goodStripFamily_segment_upper {N T L : ℕ} (μ : Measure ℝᵒᵈ)
    (b d K κ z x0 : ℝ) (hW : 0<timeWidth T μ b d K)
    {ω : Site N→ℝᵒᵈ}
    (hgood : ω∈goodStripFamily N T μ b d K κ z x0 (timeWidth T μ b d K) L)
    (a : Segment N) (hT : Seg.endTime a≤T)
    (hstart : let v := (preferredPos T μ b d:ℝ)/T
      let W := timeWidth T μ b d K
      x0-L*W≤(Seg.startPos a:ℝ)-v*Seg.startTime a ∧
      (Seg.startPos a:ℝ)-v*Seg.startTime a≤x0+((L:ℝ)+1)*W) :
    Seg.score a ω b d≤z*timeScale T μ b d := by
  let v := (preferredPos T μ b d:ℝ)/T
  let W := timeWidth T μ b d K
  let A := timeScale T μ b d
  have hA : 0<A := (by norm_num : (0:ℝ)<1).trans_le (timeScale_ge_one T μ b d)
  obtain ⟨j,hj,hlo,hhi⟩ := cover_real_window x0 ((Seg.startPos a:ℝ)-v*Seg.startTime a) W L hW hstart
  obtain ⟨p,hp⟩ := endpointScore_attained ⟨Seg.disp a,by have := Seg.dispBound a;omega⟩ (Seg.env a ω) b d
  have hs : Seg.score a ω b d=prefixScore (Seg.env a ω) b d p (Seg.len a) := hp
  have h := startStrip_good_path μ b d K κ (x0+((j:ℝ)-L)*W) z
    (goodStripFamily_at N T μ b d K κ z x0 W L j hgood hj) a p hT
    (by change _≤Seg.pathMoving a p v 0 ∧ _; rw [Seg.pathMoving_zero];exact ⟨hlo,hhi⟩)
    0 0 (Nat.zero_le _) (Nat.zero_le _)
  simp only [sub_self,abs_zero,mul_zero,zero_div,add_zero] at h
  rw [hs]
  exact (div_le_iff₀ hA).1 h


#print axioms goodStripFamily_segment_upper
end KpzJumpAudit.FiniteLPP
