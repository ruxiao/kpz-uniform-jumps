import JumpAncestorWinnerMeasurable
import JumpPieceCertificate

noncomputable section
open Classical MeasureTheory Set
namespace KpzJumpAudit.FiniteLPP

variable {Ω : Type*} [MeasurableSpace Ω]

theorem winnerMoving_eq {N : ℕ} (Z : ℕ→ℝ) (ω : Site N→ℝᵒᵈ) (b d v : ℝ)
    (n x t : ℕ) (hn : n≤N) (hx : x+n≤N) (ht : t≤n) :
    Seg.pathMoving (winnerSegment Z ω b d n x hn hx)
      (winnerPath Z ω b d n x hn hx) v t =
      (winningPosition (winnerParent Z ω b d) n x t:ℝ)-v*t := by
  have h := winnerPath_position Z ω b d n x hn hx t ht
  unfold Seg.pathMoving
  change ((winnerOrigin Z ω b d n x:ℝ)+_)-v*((0:ℝ)+t)=_
  have h' : (winnerOrigin Z ω b d n x:ℝ)+
    (vertex (winnerPath Z ω b d n x hn hx) t).2.val=
      winningPosition (winnerParent Z ω b d) n x t := by exact_mod_cast h
  rw [h',zero_add]

#print axioms winnerMoving_eq
end KpzJumpAudit.FiniteLPP
