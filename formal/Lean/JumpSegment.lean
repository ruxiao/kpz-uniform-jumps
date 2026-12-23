import JumpTranslatedConcat
import JumpFreeMean

noncomputable section
open MeasureTheory Set
namespace KpzJumpAudit.FiniteLPP

/-- All possible translated finite path segments in a bounded square.
Only the four integer parameters are stored; each score is a real
maximum over all actual admissible paths between those sites. -/
abbrev Segment (N : ℕ) := {v : Fin (N+1) × Fin (N+1) × Fin (N+1) × Fin (N+1) //
  v.1.val+v.2.2.1.val≤N ∧ v.2.1.val+v.2.2.1.val≤N ∧ v.2.2.2.val≤v.2.2.1.val}

def Seg.startTime {N : ℕ} (a : Segment N) := a.val.1.val
def Seg.startPos {N : ℕ} (a : Segment N) := a.val.2.1.val
def Seg.len {N : ℕ} (a : Segment N) := a.val.2.2.1.val
def Seg.disp {N : ℕ} (a : Segment N) := a.val.2.2.2.val
def Seg.endTime {N : ℕ} (a : Segment N) := Seg.startTime a+Seg.len a
def Seg.endPos {N : ℕ} (a : Segment N) := Seg.startPos a+Seg.disp a

theorem Seg.timeBound {N : ℕ} (a : Segment N) : Seg.startTime a+Seg.len a≤N := a.property.1
theorem Seg.spaceBound {N : ℕ} (a : Segment N) : Seg.startPos a+Seg.len a≤N := a.property.2.1
theorem Seg.dispBound {N : ℕ} (a : Segment N) : Seg.disp a≤Seg.len a := a.property.2.2

def Seg.make (N t x h e : ℕ) (ht : t+h≤N) (hx : x+h≤N) (he : e≤h) : Segment N :=
  ⟨(⟨t,by omega⟩,⟨x,by omega⟩,⟨h,by omega⟩,⟨e,by omega⟩),ht,hx,he⟩

def Seg.env {N : ℕ} (a : Segment N) (ω : Site N → ℝᵒᵈ) (v : Site (Seg.len a)) : ℝᵒᵈ :=
  ω (translateSite N (Seg.startTime a) (Seg.startPos a) (Seg.len a) (Seg.timeBound a) (Seg.spaceBound a) v)

def Seg.score {N : ℕ} (a : Segment N) (ω : Site N → ℝᵒᵈ) (b d : ℝ) : ℝ :=
  endpointScore ⟨Seg.disp a,by have := Seg.dispBound a;omega⟩ (Seg.env a ω) b d

theorem Seg.score_measurable {N : ℕ} (a : Segment N) (b d : ℝ) : Measurable (fun ω => Seg.score a ω b d) :=
  (endpoint_score_measurable _ b d).comp (Measurable.of_eval fun _ => measurable_pi_apply _)

theorem Seg.env_law {N : ℕ} (a : Segment N) (μ : Measure ℝᵒᵈ) [IsProbabilityMeasure μ] :
    MeasurePreserving (Seg.env a) (Measure.infinitePi (fun _ : Site N => μ))
      (Measure.infinitePi (fun _ : Site (Seg.len a) => μ)) :=
  translated_law μ N (Seg.startTime a) (Seg.startPos a) (Seg.len a) (Seg.timeBound a) (Seg.spaceBound a)

theorem Seg.score_read {N : ℕ} (a : Segment N) (b d : ℝ) {ω ω' : Site N → ℝᵒᵈ}
    (h : EqOn ω ω' {v | Seg.startTime a<layer v ∧ layer v≤Seg.endTime a}) :
    Seg.score a ω b d=Seg.score a ω' b d :=
  translate_endpoint_read N (Seg.startTime a) (Seg.startPos a) (Seg.len a) (Seg.timeBound a) (Seg.spaceBound a) _ b d h

def Seg.extend {N : ℕ} (a : Segment N) (h : ℕ) (z : Fin (h+1))
    (ht : Seg.endTime a+h≤N) (hx : Seg.startPos a+Seg.len a+h≤N) : Segment N :=
  Seg.make N (Seg.startTime a) (Seg.startPos a) (Seg.len a+h) (Seg.disp a+z.val)
    (by unfold Seg.endTime at ht;omega) (by omega) (by have := Seg.dispBound a;omega)

def Seg.suffix {N : ℕ} (a : Segment N) (h : ℕ) (z : Fin (h+1))
    (ht : Seg.endTime a+h≤N) (hx : Seg.startPos a+Seg.len a+h≤N) : Segment N :=
  Seg.make N (Seg.endTime a) (Seg.endPos a) h z.val ht
    (by unfold Seg.endPos;have := Seg.dispBound a;omega) (by omega)

theorem Seg.extend_score_ge {N : ℕ} (a : Segment N) (h : ℕ) (z : Fin (h+1))
    (ht : Seg.endTime a+h≤N) (hx : Seg.startPos a+Seg.len a+h≤N)
    (ω : Site N → ℝᵒᵈ) (b d : ℝ) :
    Seg.score a ω b d+Seg.score (Seg.suffix a h z ht hx) ω b d ≤
      Seg.score (Seg.extend a h z ht hx) ω b d := by
  exact translated_concat_endpoint_ge N (Seg.startTime a) (Seg.startPos a) (Seg.len a) h
    ht hx ⟨Seg.disp a,by have := Seg.dispBound a;omega⟩ z ω b d

#print axioms Seg.score_read
#print axioms Seg.extend_score_ge
end KpzJumpAudit.FiniteLPP
