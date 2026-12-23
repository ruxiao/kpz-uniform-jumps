import JumpHarrisMixedLoss

noncomputable section
open MeasureTheory Set
namespace KpzJumpAudit.FiniteLPP

/-- The common-loss slices start after an arbitrary padding u. Both
uncovered ends must be controlled; there need not be a loss at time 0. -/
theorem Seg.repeated_middle_loss {N : ℕ} (a : Segment N)
    (p : Path (Seg.len a) ⟨Seg.disp a,by have := Seg.dispBound a;omega⟩)
    (u k m : ℕ) (hkm : u+k*m≤Seg.len a) (ω : Site N → ℝᵒᵈ) (b d loss rest₁ rest₂ : ℝ)
    (H : ∀ (j : ℕ) (hj : j<k),
      Seg.score (Seg.subSegment a p (u+j*m) (u+(j+1)*m) (by nlinarith) (by
        have H := Nat.mul_le_mul_right m (Nat.succ_le_of_lt hj)
        rw [Nat.succ_eq_add_one] at H
        omega)) ω b d≤ -loss)
    (hfirst : Seg.score (Seg.subSegment a p 0 u (by omega) (by omega)) ω b d≤rest₁)
    (hlast : Seg.score (Seg.subSegment a p (u+k*m) (Seg.len a) hkm le_rfl) ω b d≤rest₂) :
    prefixScore (Seg.env a ω) b d p (Seg.len a)≤ -(k:ℝ)*loss+rest₁+rest₂ := by
  let F := fun j : ℕ => prefixScore (Seg.env a ω) b d p j
  have h0 := (Seg.subSegment_score_ge a p 0 u (by omega) (by omega) ω b d).trans hfirst
  rw [prefix_zero,sub_zero] at h0
  have hF : ∀ j≤k,F (u+j*m)≤ rest₁-(j:ℝ)*loss := by
    intro j hj
    induction j with
    | zero => simpa [F] using h0
    | succ j ih =>
      have hj' : j<k := by omega
      have hprev := ih (by omega)
      have hseg := Seg.subSegment_score_ge a p (u+j*m) (u+(j+1)*m) (by nlinarith)
        (by have H := Nat.mul_le_mul_right m (show j+1≤k by omega);omega) ω b d
      have h := hseg.trans (H j hj')
      change F (u+(j+1)*m)-F (u+j*m)≤ -loss at h
      push_cast
      linarith
  have hrem := (Seg.subSegment_score_ge a p (u+k*m) (Seg.len a) hkm le_rfl ω b d).trans hlast
  change F (Seg.len a)-F (u+k*m)≤rest₂ at hrem
  exact (show F (Seg.len a)≤ -(k:ℝ)*loss+rest₁+rest₂ from by linarith [hF k le_rfl,hrem])

#print axioms Seg.repeated_middle_loss
end KpzJumpAudit.FiniteLPP
