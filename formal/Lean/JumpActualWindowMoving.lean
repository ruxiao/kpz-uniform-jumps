import JumpActualWindowTrace
import JumpPieceCertificate

noncomputable section
open Classical MeasureTheory Set LPP.Stationary LPP.Profile
namespace KpzJumpAudit.FiniteLPP

theorem actual_window_path_moving (N : ℕ) (ω : Environment) (F : ℤ→Row)
    (hF : ∀ t,F t=update (fun i=>ω (-(LPP.site i t))) (F (t-1)))
    (b d v : ℝ) (i n x : ℕ) (hn : n≤N) (hnx : n≤x) (hx : x+n≤N) (t : ℕ) (ht : t≤n) :
    let Z := actualWindowInput F d i
    let a := winnerSegment Z (actualRect N ω) b d n x hn hx
    let p := winnerPath Z (actualRect N ω) b d n x hn hx
    Seg.pathMoving a p v t=(backTrace F (n-t) n x:ℝ)-v*t := by
  dsimp only
  have H := actual_window_path_position N ω F hF b d i n x hn hnx hx t ht
  dsimp only at H
  unfold Seg.pathMoving
  have H' : (Seg.startPos (winnerSegment (actualWindowInput F d i) (actualRect N ω) b d n x hn hx):ℝ)+
      (vertex (winnerPath (actualWindowInput F d i) (actualRect N ω) b d n x hn hx) t).2.val=
      (backTrace F (n-t) n x:ℝ) := by
    unfold Seg.globalPos at H
    exact_mod_cast H
  change _+_-v*((0:ℝ)+t)=_
  linarith

#print axioms actual_window_path_moving
end KpzJumpAudit.FiniteLPP
