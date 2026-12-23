import JumpMiddleHarris
import JumpSubPath

noncomputable section
open Classical MeasureTheory Set
namespace KpzJumpAudit.FiniteLPP

/-- Association is also valid with different score thresholds in every strip,
including when long-path barriers and common-loss slices are imposed together. -/
theorem mixed_loss_harris {N : ℕ} {J : Type*} (S : Finset J)
    (μ : Measure ℝᵒᵈ) [IsProbabilityMeasure μ]
    (P : J → Segment N → Prop) (b d : ℝ) (H : J → ℝ) :
    (∏ j∈S,(Measure.infinitePi (fun _ : Site N => μ)).real (segEvent N (P j) b d (H j))ᶜ)≤
      (Measure.infinitePi (fun _ : Site N => μ)).real (⋂ j∈S,(segEvent N (P j) b d (H j))ᶜ) := by
  let M := Measure.infinitePi (fun _ : Site N => μ)
  let E := fun j => (segEvent N (P j) b d (H j))ᶜ
  have hup j : IsUpperSet (E j) := (segEvent_lower (P j) b d (H j)).compl
  have hmeas j : MeasurableSet (E j) := (segEvent_measurable N (P j) b d (H j)).compl
  change (∏ j∈S,M.real (E j))≤M.real (⋂ j∈S,E j)
  induction S using Finset.induction_on with
  | empty => simp [probReal_univ]
  | @insert j S hj ih =>
    rw [Finset.prod_insert hj,Finset.set_biInter_insert]
    have hu : IsUpperSet (⋂ i∈S,E i) := by
      intro x y hxy hx
      simp only [mem_iInter] at hx ⊢
      exact fun i hi=>hup i hxy (hx i hi)
    have hm : MeasurableSet (⋂ i∈S,E i) := S.measurableSet_biInter fun i _=>hmeas i
    have h := AhlbergHoffman.Strict.Percolation.infinitePi_harris
      (fun _ : Site N => μ) (hup j) hu (hmeas j) hm
    exact (mul_le_mul_of_nonneg_left ih measureReal_nonneg).trans h

/-- For an actual path, loss on every chosen consecutive equal-duration
subsegment bounds its full score, if the remainder score is controlled.
There is no independence or optimizer selection in this deterministic step. -/
theorem Seg.repeated_loss {N : ℕ} (a : Segment N)
    (p : Path (Seg.len a) ⟨Seg.disp a,by have := Seg.dispBound a;omega⟩)
    (k m : ℕ) (hkm : k*m≤Seg.len a) (ω : Site N → ℝᵒᵈ) (b d loss rest : ℝ)
    (H : ∀ (j : ℕ) (hj : j<k),
      Seg.score (Seg.subSegment a p (j*m) ((j+1)*m) (by nlinarith) (by
        exact (Nat.mul_le_mul_right m (Nat.succ_le_of_lt hj)).trans hkm)) ω b d≤ -loss)
    (hr : Seg.score (Seg.subSegment a p (k*m) (Seg.len a) hkm le_rfl) ω b d≤rest) :
    prefixScore (Seg.env a ω) b d p (Seg.len a)≤ -(k:ℝ)*loss+rest := by
  let F := fun j : ℕ => prefixScore (Seg.env a ω) b d p j
  have hF : ∀ j≤k,F (j*m)≤ -(j:ℝ)*loss := by
    intro j hj
    induction j with
    | zero => simp [F,prefix_zero]
    | succ j ih =>
      have hj' : j<k := by omega
      have hprev := ih (by omega)
      have hseg := Seg.subSegment_score_ge a p (j*m) ((j+1)*m) (by nlinarith)
        ((Nat.mul_le_mul_right m (by omega : j+1≤k)).trans hkm) ω b d
      have h := hseg.trans (H j hj')
      change F ((j+1)*m)-F (j*m) ≤ -loss at h
      push_cast
      linarith
  have hrem := (Seg.subSegment_score_ge a p (k*m) (Seg.len a) hkm le_rfl ω b d).trans hr
  change F (Seg.len a)-F (k*m)≤rest at hrem
  exact (show F (Seg.len a)≤ -(k:ℝ)*loss+rest from by linarith [hF k le_rfl,hrem])

#print axioms mixed_loss_harris
#print axioms Seg.repeated_loss
end KpzJumpAudit.FiniteLPP
