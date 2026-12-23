import JumpFullSegment

noncomputable section
open MeasureTheory Set
namespace KpzJumpAudit.FiniteLPP

/-- High-score part of the cell test, including arbitrary start and end
times. The space window after both attachments grows by at most 2W
on each edge, and the probability cost is a factor four. -/
theorem cellHigh_probability (N T l m k : ℕ) (hT : 0<T) (hN : l+T+m≤N)
    (μ : Measure ℝᵒᵈ) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ w ∂μ,0≤OrderDual.ofDual w ∧ OrderDual.ofDual w≤1)
    (b d K z H L U : ℝ) (hK : 3≤K) (hz : 4*(K+1)≤z)
    (hfree : ∀ h,freeMean h μ b d≤0)
    (hm : m+1≤k*timeWidth T μ b d K)
    (hH : z*timeScale T μ b d < H-4*timeScale T μ b d)
    (hl : (l:ℝ)≤L-2*(timeWidth T μ b d K:ℝ))
    (hr : U+2*(timeWidth T μ b d K:ℝ)≤(l:ℝ)+m)
    (P : Segment N → Prop)
    (hpad : ∀ a,P a → Seg.endTime a≤T ∧ T≤Seg.startPos a ∧ Seg.startPos a+T≤N)
    (hwin : ∀ a,P a → L≤movingStart ((preferredPos T μ b d:ℝ)/T) a ∧
      movingStart ((preferredPos T μ b d:ℝ)/T) a≤U) :
    (Measure.infinitePi (fun _ : Site N => μ)).real (segEvent N P b d H) ≤ 4*(k*(8/z)) := by
  have hTN : T≤N := by omega
  let Q := backwardP N μ b d (forwardP N T μ b d P)
  have h1 := doubleExtension_probability N T hTN μ hμ b d H P hpad
  have hQ (a : Segment N) (ha : Q a) :
      Seg.startTime a=0 ∧ Seg.len a=T ∧ l≤Seg.startPos a ∧ Seg.startPos a≤l+m := by
    obtain ⟨s,hs,ht,hend,hmove,_⟩ := doubleExtension_geometry N T hT hTN μ hμ b d K hK P hpad a ha
    obtain ⟨hL,hU⟩ := hwin s hs
    have hlen : Seg.len a=T := by unfold Seg.endTime at hend;omega
    have he : movingStart ((preferredPos T μ b d:ℝ)/T) a=(Seg.startPos a:ℝ) := by simp [movingStart,ht]
    rw [he,abs_le] at hmove
    refine ⟨ht,hlen,?_,?_⟩
    · exact_mod_cast (show (l:ℝ)≤Seg.startPos a by linarith only [hl,hmove.1,hL])
    · exact_mod_cast (show (Seg.startPos a:ℝ)≤(l:ℝ)+m by linarith only [hr,hmove.2,hU])
  have h2 := fullSegment_freeHigh_bound N T l m k hN μ hμ b d K z (H-4*timeScale T μ b d) hK hz hfree hm hH Q hQ
  linarith only [h1,h2]

#print axioms cellHigh_probability
end KpzJumpAudit.FiniteLPP
