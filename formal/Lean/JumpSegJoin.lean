import JumpSegment

noncomputable section
namespace KpzJumpAudit.FiniteLPP

theorem Seg.ext_coords {N : ℕ} {a c : Segment N}
    (ht : Seg.startTime a=Seg.startTime c)
    (hx : Seg.startPos a=Seg.startPos c)
    (hl : Seg.len a=Seg.len c)
    (hd : Seg.disp a=Seg.disp c) : a=c := by
  apply Subtype.ext
  apply Prod.ext
  · exact Fin.ext ht
  · apply Prod.ext
    · exact Fin.ext hx
    · apply Prod.ext
      · exact Fin.ext hl
      · exact Fin.ext hd

/-- The score of the full segment dominates the sum of two adjacent
subsegment scores, on the same environment. -/
theorem Seg.concat_ge {N : ℕ} (a c f : Segment N)
    (ht : Seg.endTime a=Seg.startTime c) (hx : Seg.endPos a=Seg.startPos c)
    (hft : Seg.startTime f=Seg.startTime a) (hfx : Seg.startPos f=Seg.startPos a)
    (hfl : Seg.len f=Seg.len a+Seg.len c) (hfd : Seg.disp f=Seg.disp a+Seg.disp c)
    (ω : Site N → ℝᵒᵈ) (b d : ℝ) :
    Seg.score a ω b d + Seg.score c ω b d ≤ Seg.score f ω b d := by
  let h := Seg.len c
  let z : Fin (h+1) := ⟨Seg.disp c,by have := Seg.dispBound c;omega⟩
  have ht' : Seg.endTime a+h≤N := by rw [ht]; exact Seg.timeBound c
  have hx' : Seg.startPos a+Seg.len a+h≤N := by
    have H := Seg.spaceBound f
    rw [hfx,hfl] at H
    simpa only [h,Nat.add_assoc] using H
  have hc : Seg.suffix a h z ht' hx'=c := Seg.ext_coords ht hx rfl rfl
  have hf : Seg.extend a h z ht' hx'=f :=
    Seg.ext_coords hft.symm hfx.symm hfl.symm hfd.symm
  have hcat := Seg.extend_score_ge a h z ht' hx' ω b d
  rwa [hc,hf] at hcat

/-- Concatenation of three actual segments sharing both joints. -/
theorem Seg.three_concat_ge {N : ℕ} (a c e f : Segment N)
    (ht : Seg.endTime a=Seg.startTime c) (hx : Seg.endPos a=Seg.startPos c)
    (ht' : Seg.endTime c=Seg.startTime e) (hx' : Seg.endPos c=Seg.startPos e)
    (hft : Seg.startTime f=Seg.startTime a) (hfx : Seg.startPos f=Seg.startPos a)
    (hfl : Seg.len f=Seg.len a+Seg.len c+Seg.len e)
    (hfd : Seg.disp f=Seg.disp a+Seg.disp c+Seg.disp e)
    (ω : Site N → ℝᵒᵈ) (b d : ℝ) :
    Seg.score a ω b d+Seg.score c ω b d+Seg.score e ω b d ≤ Seg.score f ω b d := by
  have h1 := Seg.timeBound f
  have h2 := Seg.spaceBound f
  rw [hft,hfl] at h1
  rw [hfx,hfl] at h2
  let g := Seg.make N (Seg.startTime a) (Seg.startPos a) (Seg.len a+Seg.len c)
    (Seg.disp a+Seg.disp c) (by omega) (by omega)
    (by have := Seg.dispBound a;have := Seg.dispBound c;omega)
  have hge := Seg.concat_ge a c g ht hx rfl rfl rfl rfl ω b d
  have hgt : Seg.endTime g=Seg.startTime e := by
    unfold Seg.endTime at ht ht' ⊢
    change Seg.startTime a+(Seg.len a+Seg.len c)=Seg.startTime e
    omega
  have hgx : Seg.endPos g=Seg.startPos e := by
    unfold Seg.endPos at hx hx' ⊢
    change Seg.startPos a+(Seg.disp a+Seg.disp c)=Seg.startPos e
    omega
  have hfull := Seg.concat_ge g e f hgt hgx hft hfx hfl hfd ω b d
  linarith only [hge,hfull]

#print axioms Seg.three_concat_ge
end KpzJumpAudit.FiniteLPP
