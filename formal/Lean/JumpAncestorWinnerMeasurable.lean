import JumpAncestorMeasurableBasic
import JumpActualWinner

noncomputable section
open Classical MeasureTheory Set
namespace KpzJumpAudit.FiniteLPP

variable {Ω : Type*} [MeasurableSpace Ω]

theorem winnerPosition_measurable {N : ℕ} (Z : Ω→ℕ→ℝ) (ω : Ω→Site N→ℝᵒᵈ)
    (b d : ℝ) (hZ : ∀ x, Measurable (fun s=>Z s x))
    (hω : ∀ v,Measurable (fun s=>ω s v)) (n x t : ℕ) :
    Measurable (fun s=>winningPosition (winnerParent (Z s) (ω s) b d) n x t) := by
  apply winningPosition_measurable
  intro u y
  exact layerParent_measurable Z (fun s=>rectWeight (ω s)) b d hZ
    (fun j k=>hω (time N j,time N k)) u y

theorem winnerScore_measurable {N : ℕ} (Z : Ω→ℕ→ℝ) (ω : Ω→Site N→ℝᵒᵈ)
    (b d : ℝ) (hZ : ∀ x, Measurable (fun s=>Z s x))
    (hω : ∀ v,Measurable (fun s=>ω s v)) (n x : ℕ) (hn : n≤N) (hx : x+n≤N) :
    Measurable (fun s=>prefixScore (Seg.env (winnerSegment (Z s) (ω s) b d n x hn hx) (ω s))
      b d (winnerPath (Z s) (ω s) b d n x hn hx) n) := by
  have he (s : Ω) := winnerPath_value (Z s) (ω s) b d n x hn hx
  dsimp only at he
  have hEq : (fun s=>prefixScore (Seg.env (winnerSegment (Z s) (ω s) b d n x hn hx) (ω s))
      b d (winnerPath (Z s) (ω s) b d n x hn hx) n) =
      (fun s=>layerValue (Z s) (rectWeight (ω s)) b d n x-Z s (winnerOrigin (Z s) (ω s) b d n x)) := by
    funext s
    have h := he s
    change _=Z s (winnerOrigin (Z s) (ω s) b d n x)+_ at h
    linarith
  rw [hEq]
  apply Measurable.sub
  · exact layerValue_measurable Z (fun s=>rectWeight (ω s)) b d hZ
      (fun j k=>hω (time N j,time N k)) n x
  · exact measurable_countable_select (fun j s=>Z s j) hZ _
      (winnerPosition_measurable Z ω b d hZ hω n x 0)

#print axioms winnerPosition_measurable
#print axioms winnerScore_measurable
end KpzJumpAudit.FiniteLPP
