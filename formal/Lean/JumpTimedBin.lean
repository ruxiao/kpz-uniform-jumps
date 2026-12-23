import JumpBinDecay

noncomputable section
open MeasureTheory Set
namespace KpzJumpAudit.FiniteLPP

def timedBinPair {N : ℕ} (t T : ℕ) (W c s : ℝ) (i j : ℤ) (a : Segment N) : Prop :=
  Seg.startTime a=t ∧ Seg.len a=T ∧ Seg.startPos a+T≤N-t ∧
    s+(i:ℝ)*W≤(Seg.startPos a:ℝ) ∧ (Seg.startPos a:ℝ)≤s+((i:ℝ)+1)*W ∧
    s+c+(j:ℝ)*W≤(Seg.endPos a:ℝ) ∧ (Seg.endPos a:ℝ)≤s+c+((j:ℝ)+1)*W

theorem binWeight_ge (N : ℕ) (P : Segment N → Prop) (b d θ A : ℝ)
    (ω : Site N → ℝᵒᵈ) (a : Segment N) (h : P a) :
    Real.exp (θ*(Seg.score a ω b d/A))≤binWeight N P b d θ A ω := by
  classical
  unfold binWeight
  have hh := Finset.le_sup' (s := (Finset.univ : Finset (Option (Segment N))))
    (fun a => match a with | none => 0 | some a => if P a then Real.exp (θ*(Seg.score a ω b d/A)) else 0)
    (Finset.mem_univ (some a))
  simp only [if_pos h] at hh
  exact hh

theorem timedBin_read (N t T : ℕ) (W c s : ℝ) (i j : ℤ) (b d θ A : ℝ)
    (ω ω' : Site N → ℝᵒᵈ)
    (he : EqOn ω ω' {v | t<layer v ∧ layer v≤t+T}) :
    binWeight N (timedBinPair t T W c s i j) b d θ A ω=
      binWeight N (timedBinPair t T W c s i j) b d θ A ω' := by
  classical
  unfold binWeight
  congr 1
  funext a
  cases a with
  | none => rfl
  | some a =>
    by_cases ha : timedBinPair t T W c s i j a
    · simp only [if_pos ha]
      have hs := Seg.score_read a b d (ω := ω) (ω' := ω') (by
        intro v hv
        apply he
        obtain ⟨hs,hl,_,_,_,_,_⟩ := ha
        change Seg.startTime a<layer v ∧ layer v≤Seg.endTime a at hv
        change t<layer v ∧ layer v≤t+T
        simpa only [Seg.endTime,hs,hl] using hv)
      rw [hs]
    · simp [ha]

/-- The timed bin weight is dominated by the same bin weight in a fresh
coordinate-restricted iid array. No independence between different
bin pairs within a strip is claimed. -/
theorem timedBin_translate (N t T : ℕ) (ht : t≤N) (W c s : ℝ) (i j : ℤ)
    (b d θ A : ℝ) (ω : Site N → ℝᵒᵈ) :
    binWeight N (timedBinPair t T W c s i j) b d θ A ω ≤
      binWeight (N-t) (fullBinPair T W c s i j) b d θ A
        (fun v => ω (translateSite N t 0 (N-t) (by omega) (by omega) v)) := by
  classical
  let X (v : Site (N-t)) := ω (translateSite N t 0 (N-t) (by omega) (by omega) v)
  unfold binWeight
  apply Finset.sup'_le
  intro a _
  cases a with
  | none => exact binWeight_nonneg (N-t) (fullBinPair T W c s i j) b d θ A X
  | some a =>
    by_cases ha : timedBinPair t T W c s i j a
    · simp only [if_pos ha]
      obtain ⟨hs,hl,hpad,h1,h2,h3,h4⟩ := ha
      let a' := Seg.make (N-t) 0 (Seg.startPos a) T (Seg.disp a)
        (by have := Seg.timeBound a;omega) hpad (by have := Seg.dispBound a;omega)
      have hp : fullBinPair T W c s i j a' := ⟨rfl,rfl,h1,h2,h3,h4⟩
      have hscore : Seg.score a ω b d=Seg.score a' X b d := by
        unfold Seg.score
        -- eliminate the segment-length equality by using its original fields
        obtain ⟨⟨tt,xx,hh,ee⟩,ha⟩ := a
        change tt.val=t at hs
        change hh.val=T at hl
        subst T
        congr 1
        funext v
        unfold Seg.env X
        congr 1
        apply Prod.ext <;> apply Fin.ext <;> simp [translateSite,a',Seg.make,Seg.startTime,Seg.startPos,Seg.len,hs]
      rw [hscore]
      exact binWeight_ge (N-t) (fullBinPair T W c s i j) b d θ A X a' hp
    · simp only [if_neg ha]
      exact binWeight_nonneg (N-t) (fullBinPair T W c s i j) b d θ A X

#print axioms timedBin_read
#print axioms timedBin_translate
end KpzJumpAudit.FiniteLPP
