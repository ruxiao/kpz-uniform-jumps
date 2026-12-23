import JumpMiddleCover
import JumpMiddleFar

noncomputable section
open MeasureTheory Set
namespace KpzJumpAudit.FiniteLPP

/-- P2 reduction with both events on the same finite iid array: the
positive-probability common loss on a rectangle and the high-score
far-displacement exclusion combine by Harris, not a union bound. -/
theorem middle_window_loss_of_rect {N : ℕ} (μ : Measure ℝᵒᵈ) [IsProbabilityMeasure μ]
    (b d H p q : ℝ) (near far all : Segment N → Prop)
    (hcover : ∀ a,all a → near a ∨ far a) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hnear : p ≤ (Measure.infinitePi (fun _ : Site N => μ)).real (segEvent N near b d H)ᶜ)
    (hfar : q ≤ (Measure.infinitePi (fun _ : Site N => μ)).real (segEvent N far b d H)ᶜ) :
    p*q ≤ (Measure.infinitePi (fun _ : Site N => μ)).real (segEvent N all b d H)ᶜ := by
  let M := Measure.infinitePi (fun _ : Site N => μ)
  let L := (segEvent N near b d H)ᶜ
  let R := (segEvent N far b d H)ᶜ
  have hCorr := AhlbergHoffman.Strict.Percolation.infinitePi_harris
    (fun _ : Site N => μ) (segEvent_lower near b d H).compl
    (segEvent_lower far b d H).compl
    (segEvent_measurable N near b d H).compl (segEvent_measurable N far b d H).compl
  have hsub : L∩R⊆(segEvent N all b d H)ᶜ := by
    rintro ω ⟨hl,hr⟩ hw
    obtain ⟨a,ha,hs⟩ := hw
    rcases hcover a ha with hn|hf
    · exact hl ⟨a,hn,hs⟩
    · exact hr ⟨a,hf,hs⟩
  exact (mul_le_mul hnear hfar hq measureReal_nonneg).trans (hCorr.trans (measureReal_mono (μ:=M) hsub))

/-- Starting/terminal near and far split, using only arithmetic of
actual moving coordinates. Here x is the integer start anchor at its
fixed time, or the integer terminal anchor on the later time cut. -/
def middleWindowPred {N : ℕ} (u m i W : ℕ) (terminal : Bool) (a : Segment N) : Prop :=
  Seg.startTime a=u ∧ Seg.len a=m ∧
    (if terminal then i ≤ Seg.endPos a ∧ Seg.endPos a < i+W
    else i ≤ Seg.startPos a ∧ Seg.startPos a < i+W)

theorem middle_window_far_cover {N : ℕ} (T u m i W : ℕ) (v : ℝ) (L : ℕ)
    (hT : u+m ≤ T) (hv : 0 ≤ v) (hW : 0 < W) (terminal : Bool)
    (hpad : L*W+⌊v*m⌋₊+1 ≤ i)
    (a : Segment N) (ha : middleWindowPred u m i W terminal a) :
    let c := ⌊v*m⌋₊
    let x0 := if terminal then (i:ℝ)-v*(u+m) else (i:ℝ)-v*u
    (if terminal then middleRectPred u m (i-c-L*W-1) i ((2*L+3)*W) W a
     else middleRectPred u m i (i+c-L*W) W ((2*L+3)*W) a) ∨
      farMiddlePred T u m v W x0 (L*W) terminal a := by
  dsimp only
  let c := ⌊v*m⌋₊
  have hc : (c:ℝ) ≤ v*m := Nat.floor_le (by positivity)
  have hc' : v*m < (c:ℝ)+1 := Nat.lt_floor_add_one _
  have hm := ha.2.1
  have ht := ha.1
  have hT' : Seg.endTime a ≤ T := by rw [Seg.endTime,ht,hm]; exact hT
  have hD : (Seg.endPos a:ℝ)-(Seg.startPos a:ℝ)=(Seg.disp a:ℝ) := by
    unfold Seg.endPos
    push_cast
    ring
  by_cases hfar : (L:ℝ)*W ≤ |(Seg.disp a:ℝ)-v*m|
  · right
    refine ⟨ht,hm,hT',?_,?_,hfar⟩
    · cases terminal
      · have hh := ha.2.2.1
        change (i:ℝ)-v*u ≤ (Seg.startPos a:ℝ)-v*Seg.startTime a
        rw [ht]
        exact sub_le_sub_right (by exact_mod_cast hh) _
      · have hh := ha.2.2.1
        change (i:ℝ)-v*((u:ℝ)+m) ≤ (Seg.endPos a:ℝ)-v*Seg.endTime a
        rw [Seg.endTime,ht,hm]
        push_cast
        exact sub_le_sub_right (by exact_mod_cast hh) _
    · cases terminal
      · have hh := ha.2.2.2
        change (Seg.startPos a:ℝ)-v*Seg.startTime a ≤ (i:ℝ)-v*u+W
        rw [ht]
        have hi : (Seg.startPos a:ℝ) < i+W := by exact_mod_cast hh
        linarith only [hi]
      · have hh := ha.2.2.2
        change (Seg.endPos a:ℝ)-v*Seg.endTime a ≤ (i:ℝ)-v*((u:ℝ)+m)+W
        rw [Seg.endTime,ht,hm]
        push_cast
        have hi : (Seg.endPos a:ℝ) < i+W := by exact_mod_cast hh
        linarith only [hi]
  · left
    have hnear := abs_lt.mp (lt_of_not_ge hfar)
    have hWr : (1:ℝ) ≤ W := by exact_mod_cast hW
    cases terminal
    · have hi := ha.2.2.1
      have hj := ha.2.2.2
      change middleRectPred u m i (i+c-L*W) W ((2*L+3)*W) a
      refine ⟨ht,hm,hi,hj,?_,?_⟩
      · have H : (i:ℝ) ≤ Seg.startPos a := by exact_mod_cast hi
        have HH : (i:ℝ)+c-L*W ≤ Seg.endPos a := by linarith only [hnear.1,hD,H,hc]
        have hh : L*W ≤ i+c := by omega
        exact_mod_cast (show ((i+c-L*W:ℕ):ℝ) ≤ Seg.endPos a by rw [Nat.cast_sub hh];push_cast;exact HH)
      · have H : (Seg.startPos a:ℝ) < i+W := by exact_mod_cast hj
        have HH : (Seg.endPos a:ℝ) < (i:ℝ)+c-L*W+(2*L+3)*W := by nlinarith only [hnear.2,hD,H,hc',hWr]
        have hh : L*W ≤ i+c := by omega
        exact_mod_cast (show (Seg.endPos a:ℝ) < ((i+c-L*W+(2*L+3)*W:ℕ):ℝ) by push_cast [Nat.cast_sub hh];exact HH)
    · have hi := ha.2.2.1
      have hj := ha.2.2.2
      change middleRectPred u m (i-c-L*W-1) i ((2*L+3)*W) W a
      refine ⟨ht,hm,?_,?_,hi,hj⟩
      · have H : (i:ℝ) ≤ Seg.endPos a := by exact_mod_cast hi
        have HH : (i:ℝ)-c-L*W-1 ≤ Seg.startPos a := by linarith only [hnear.2,hD,H,hc']
        have hh : c ≤ i := by omega
        have hh' : L*W ≤ i-c := by omega
        have hh'' : 1 ≤ i-c-L*W := by omega
        exact_mod_cast (show ((i-c-L*W-1:ℕ):ℝ) ≤ Seg.startPos a by rw [Nat.cast_sub hh'',Nat.cast_sub hh',Nat.cast_sub hh];norm_num;linarith only [HH])
      · have H : (Seg.endPos a:ℝ) < i+W := by exact_mod_cast hj
        have HH : (Seg.startPos a:ℝ) < (i:ℝ)-c-L*W-1+(2*L+3)*W := by nlinarith only [hnear.1,hD,H,hc,hWr]
        have hh : c ≤ i := by omega
        have hh' : L*W ≤ i-c := by omega
        have hh'' : 1 ≤ i-c-L*W := by omega
        exact_mod_cast (show (Seg.startPos a:ℝ) < ((i-c-L*W-1+(2*L+3)*W:ℕ):ℝ) by push_cast [Nat.cast_sub hh'',Nat.cast_sub hh',Nat.cast_sub hh];exact HH)

#print axioms middle_window_loss_of_rect
#print axioms middle_window_far_cover
end KpzJumpAudit.FiniteLPP
