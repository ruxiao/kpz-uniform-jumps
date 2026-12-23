import JumpAncestorActualSlice

noncomputable section
open Classical
namespace KpzJumpAudit.FiniteLPP

/-- A high total score plus a uniform upper bound for all subsegments
gives the same order lower bound on both outer restrictions. This
uses additivity of the actual score, not an independent reoptimization. -/
theorem packing_restriction_score {N : ℕ} (a : Segment N)
    (p : Path (Seg.len a) ⟨Seg.disp a,by have := Seg.dispBound a;omega⟩)
    (i j : ℕ) (hi : i≤Seg.len a) (hj : j≤Seg.len a)
    (ω : Site N→ℝᵒᵈ) (b d L U : ℝ)
    (hfull : -L≤prefixScore (Seg.env a ω) b d p (Seg.len a))
    (hupper : ∀ s t (hst : s≤t) (ht : t≤Seg.len a),
      prefixScore (Seg.env (Seg.subSegment a p s t hst ht) ω) b d
        (subPath p s t hst ht) (t-s)≤U) :
    -L-U≤prefixScore (Seg.env (Seg.subSegment a p 0 i (Nat.zero_le _) hi) ω) b d
      (subPath p 0 i (Nat.zero_le _) hi) i ∧
    -L-U≤prefixScore (Seg.env (Seg.subSegment a p j (Seg.len a) hj le_rfl) ω) b d
      (subPath p j (Seg.len a) hj le_rfl) (Seg.len a-j) := by
  have H₁ := hupper i (Seg.len a) hi le_rfl
  rw [Seg.actual_subSegment_score] at H₁
  have H₂ := hupper 0 j (Nat.zero_le _) hj
  rw [Seg.actual_subSegment_score,prefix_zero,sub_zero] at H₂
  constructor
  · have H := Seg.actual_subSegment_score a p 0 i (Nat.zero_le _) hi ω b d
    simp only [Nat.sub_zero,prefix_zero,sub_zero] at H
    rw [H]
    linarith
  · rw [Seg.actual_subSegment_score]
    linarith

#print axioms packing_restriction_score
end KpzJumpAudit.FiniteLPP
