import JumpActualWinner

noncomputable section
open Classical
namespace KpzJumpAudit.FiniteLPP

def ancestorCount {N : ℕ} (Z : ℕ→ℝ) (ω : Site N→ℝᵒᵈ) (b d : ℝ)
    (n x w : ℕ) : ℕ :=
  ((Finset.range (w+1)).image (fun j=>winnerOrigin Z ω b d n (x+j))).card

end KpzJumpAudit.FiniteLPP
