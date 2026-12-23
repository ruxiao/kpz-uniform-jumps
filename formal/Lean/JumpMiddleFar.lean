import JumpTerminalExponential
import JumpSegmentWitness

noncomputable section
open MeasureTheory Set
namespace KpzJumpAudit.FiniteLPP

theorem Seg.pathMoving_zero {N : ℕ} (a : Segment N)
    (p : Path (Seg.len a) ⟨Seg.disp a,by have := Seg.dispBound a;omega⟩) (v : ℝ) :
    Seg.pathMoving a p v 0=(Seg.startPos a:ℝ)-v*Seg.startTime a := by
  unfold Seg.pathMoving
  simp [vertex,time,p.property.1]

theorem Seg.pathMoving_last {N : ℕ} (a : Segment N)
    (p : Path (Seg.len a) ⟨Seg.disp a,by have := Seg.dispBound a;omega⟩) (v : ℝ) :
    Seg.pathMoving a p v (Seg.len a)=(Seg.endPos a:ℝ)-v*Seg.endTime a := by
  have ee := vertex_after_end p (Seg.len a) le_rfl
  have he : (vertex p (Seg.len a)).2.val=Seg.disp a := by rw [ee]
  unfold Seg.pathMoving Seg.endPos Seg.endTime
  rw [he]
  push_cast
  ring

/-- Common moving-window convention for either the initial or terminal
cut of a segment. -/
def Seg.windowPos {N : ℕ} (a : Segment N) (v : ℝ) (terminal : Bool) : ℝ :=
  if terminal then (Seg.endPos a:ℝ)-v*Seg.endTime a else (Seg.startPos a:ℝ)-v*Seg.startTime a

def farMiddlePred {N : ℕ} (T u m : ℕ) (v W x D : ℝ) (terminal : Bool)
    (a : Segment N) : Prop :=
  Seg.startTime a=u ∧ Seg.len a=m ∧ Seg.endTime a≤T ∧
    x≤Seg.windowPos a v terminal ∧ Seg.windowPos a v terminal≤x+W ∧
    D≤|(Seg.disp a:ℝ)-v*m|

/-- Any high middle score with large displacement is a witness for the
already verified strip exponential tail. Holds in either direction. -/
theorem middle_far_subset (N T u m : ℕ) (μ : Measure ℝᵒᵈ) (b d K κ x D z : ℝ)
    (terminal : Bool) (hA : 0<timeScale T μ b d)
    (hW : 0<(timeWidth T μ b d K:ℝ)) (hκ : 0≤κ)
    (hz : z+1/8<κ*D/timeWidth T μ b d K) :
    let v := (preferredPos T μ b d:ℝ)/T
    let W := timeWidth T μ b d K
    let A := timeScale T μ b d
    segEvent N (farMiddlePred T u m v W x D terminal) b d (-A/8)⊆
      (if terminal then normalizedTerminalStrip N T μ b d K κ x z
       else normalizedStartStrip N T μ b d K κ x z) := by
  dsimp only
  let v := (preferredPos T μ b d:ℝ)/T
  let W := timeWidth T μ b d K
  let A := timeScale T μ b d
  rintro ω ⟨a,ha,hs⟩
  obtain ⟨ht,hl,hT,hlo,hhi,hD⟩ := ha
  obtain ⟨p,hp⟩ := endpointScore_attained ⟨Seg.disp a,by have := Seg.dispBound a;omega⟩ (Seg.env a ω) b d
  have hscore : Seg.score a ω b d=prefixScore (Seg.env a ω) b d p (Seg.len a) := hp
  have hv0 := Seg.pathMoving_zero a p v
  have hv1 := Seg.pathMoving_last a p v
  have hvD : Seg.pathMoving a p v (Seg.len a)-Seg.pathMoving a p v 0=(Seg.disp a:ℝ)-v*m := by
    rw [hv0,hv1]
    unfold Seg.endTime Seg.endPos
    push_cast
    rw [hl]
    ring
  have hs' : -(1/8:ℝ)≤Seg.score a ω b d/A := by
    apply (le_div_iff₀ hA).mpr
    linarith only [hs]
  have hD' : κ*D/W≤κ*|(Seg.disp a:ℝ)-v*m|/W := by
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hD hκ) hW.le
  have hpen : z<(prefixScore (Seg.env a ω) b d p (Seg.len a)-prefixScore (Seg.env a ω) b d p 0)/A+
      κ*|Seg.pathMoving a p v (Seg.len a)-Seg.pathMoving a p v 0|/W := by
    rw [prefix_zero,sub_zero,←hscore,hvD]
    linarith only [hs',hD',hz]
  cases terminal
  · simp only [Bool.false_eq_true,if_false]
    refine ⟨a,p,Seg.len a,0,le_rfl,Nat.zero_le _,hT,?_,?_,hpen⟩
    · rw [hv0]; exact hlo
    · rw [hv0]; exact hhi
  · simp only [if_true]
    refine ⟨a,p,Seg.len a,0,le_rfl,Nat.zero_le _,hT,?_,?_,hpen⟩
    · rw [hv1]; exact hlo
    · rw [hv1]; exact hhi

#print axioms middle_far_subset
end KpzJumpAudit.FiniteLPP
