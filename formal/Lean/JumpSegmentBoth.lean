import JumpSegmentWitness
import JumpDrift

noncomputable section
open MeasureTheory Set
namespace KpzJumpAudit.FiniteLPP

def movingStart {N : ℕ} (v : ℝ) (a : Segment N) : ℝ :=
  (Seg.startPos a:ℝ)-v*Seg.startTime a

def movingDisp {N : ℕ} (v : ℝ) (a : Segment N) : ℝ :=
  (Seg.disp a:ℝ)-v*Seg.len a

/-- Both adaptive extensions applied to a segment whose initial spatial
position is padded by T on each side. In the moving frame each
attachment changes displacement by at most 2W_T, and the initial
coordinate changes by at most 2W_T total. -/
theorem doubleExtension_geometry (N T : ℕ) (hT : 0<T) (hTN : T≤N)
    (μ : Measure ℝᵒᵈ) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ w ∂μ,0≤OrderDual.ofDual w ∧ OrderDual.ofDual w≤1)
    (b d K : ℝ) (hK : 3≤K) (P : Segment N → Prop)
    (hpad : ∀ a, P a → Seg.endTime a≤T ∧ T≤Seg.startPos a ∧ Seg.startPos a+T≤N)
    (a'' : Segment N) (ha : backwardP N μ b d (forwardP N T μ b d P) a'') :
    ∃ a : Segment N, P a ∧ Seg.startTime a''=0 ∧ Seg.endTime a''=T ∧
      |movingStart ((preferredPos T μ b d:ℝ)/T) a''-movingStart ((preferredPos T μ b d:ℝ)/T) a|≤2*(timeWidth T μ b d K:ℝ) ∧
      |movingDisp ((preferredPos T μ b d:ℝ)/T) a''-movingDisp ((preferredPos T μ b d:ℝ)/T) a|≤4*(timeWidth T μ b d K:ℝ) := by
  obtain ⟨a',hx',hN',hpa',rfl⟩ := ha
  obtain ⟨a,haT,hx,ht,hpa,rfl⟩ := hpa'
  let s := Seg.startTime a
  let h := T-Seg.endTime a
  let j := preferredPos s μ b d
  let k := preferredPos h μ b d
  let v := (preferredPos T μ b d:ℝ)/T
  have hs : s≤T := by unfold s Seg.endTime at *;omega
  have hh : h≤T := Nat.sub_le ..
  have hj : j≤Seg.startPos a := by have := preferredPos_le s μ b d;have := (hpad a hpa).2.1;omega
  have h1 := preferredPos_linear_drift T hT μ hμ b d K hK s hs
  have h2 := preferredPos_linear_drift T hT μ hμ b d K hK h hh
  refine ⟨a,hpa,rfl,?_,?_,?_⟩
  · change 0+(s+(Seg.len a+h))=T
    unfold s h Seg.endTime at *
    omega
  · change |((Seg.startPos a-j:ℕ):ℝ)-v*0-((Seg.startPos a:ℝ)-v*s)|≤_
    rw [Nat.cast_sub hj]
    have he : (Seg.startPos a:ℝ)-j-v*0-((Seg.startPos a:ℝ)-v*s) = -(j-v*s) := by ring
    rw [he,abs_neg]
    exact h1
  · change |((j+(Seg.disp a+k):ℕ):ℝ)-v*((s+(Seg.len a+h):ℕ):ℝ)-((Seg.disp a:ℝ)-v*Seg.len a)|≤_
    push_cast
    have he : (j:ℝ)+((Seg.disp a:ℝ)+k)-v*((s:ℝ)+((Seg.len a:ℝ)+(h:ℝ)))-((Seg.disp a:ℝ)-v*Seg.len a) =
      ((j:ℝ)-v*s)+(k-v*h) := by push_cast;ring
    rw [he]
    exact (abs_add_le _ _).trans (by linarith only [h1,h2])

theorem doubleExtension_probability (N T : ℕ) (hTN : T≤N)
    (μ : Measure ℝᵒᵈ) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ w ∂μ,0≤OrderDual.ofDual w ∧ OrderDual.ofDual w≤1)
    (b d H : ℝ) (P : Segment N → Prop)
    (hpad : ∀ a, P a → Seg.endTime a≤T ∧ T≤Seg.startPos a ∧ Seg.startPos a+T≤N) :
    (Measure.infinitePi (fun _ : Site N => μ)).real (segEvent N P b d H) ≤
      4*(Measure.infinitePi (fun _ : Site N => μ)).real
        (segEvent N (backwardP N μ b d (forwardP N T μ b d P)) b d (H-4*timeScale T μ b d)) := by
  have hc (a : Segment N) (ha : P a) : Seg.condition T a := by
    obtain ⟨h1,h2,h3⟩ := hpad a ha
    exact ⟨h1,by omega⟩
  have h1 := forward_extend_probability N T hTN μ hμ b d H P hc
  have hP' (a' : Segment N) (ha' : forwardP N T μ b d P a') :
      Seg.endTime a'≤T ∧ preferredPos (Seg.startTime a') μ b d≤Seg.startPos a' ∧
      Seg.startPos a'-preferredPos (Seg.startTime a') μ b d+Seg.startTime a'+Seg.len a'≤N := by
    obtain ⟨a,ht,hx,ht',ha,rfl⟩ := ha'
    obtain ⟨h1,h2,h3⟩ := hpad a ha
    change Seg.startTime a+(Seg.len a+(T-Seg.endTime a))≤T ∧
      preferredPos (Seg.startTime a) μ b d≤Seg.startPos a ∧
      Seg.startPos a-preferredPos (Seg.startTime a) μ b d+Seg.startTime a+(Seg.len a+(T-Seg.endTime a))≤N
    have hh := preferredPos_le (Seg.startTime a) μ b d
    unfold Seg.endTime at *
    omega
  have h2 := backward_extend_probability N T hTN μ hμ b d (H-2*timeScale T μ b d)
    (forwardP N T μ b d P) hP'
  have he : H-2*timeScale T μ b d-2*timeScale T μ b d=H-4*timeScale T μ b d := by ring
  rw [he] at h2
  linarith only [h1,h2]

#print axioms doubleExtension_geometry
#print axioms doubleExtension_probability
end KpzJumpAudit.FiniteLPP
