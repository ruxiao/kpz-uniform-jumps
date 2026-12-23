import JumpSegmentWitness
import LPP.Vendor.FPP.HarrisInequality

noncomputable section
open MeasureTheory Set
namespace KpzJumpAudit.FiniteLPP

/-- Positive association for every finite collection of actual LPP
no-high-score events. The reversed real order makes each loss event
an upper set, so the imported Harris inequality applies directly. -/
theorem common_loss_harris {N : ℕ} {J : Type*} (S : Finset J)
    (μ : Measure ℝᵒᵈ) [IsProbabilityMeasure μ]
    (P : J → Segment N → Prop) (b d H : ℝ) :
    (∏ j∈S,(Measure.infinitePi (fun _ : Site N => μ)).real (segEvent N (P j) b d H)ᶜ)≤
      (Measure.infinitePi (fun _ : Site N => μ)).real (⋂ j∈S,(segEvent N (P j) b d H)ᶜ) := by
  classical
  let M := Measure.infinitePi (fun _ : Site N => μ)
  let E := fun j => (segEvent N (P j) b d H)ᶜ
  have hup j : IsUpperSet (E j) := (segEvent_lower (P j) b d H).compl
  have hmeas j : MeasurableSet (E j) := (segEvent_measurable N (P j) b d H).compl
  change (∏ j∈S,M.real (E j))≤M.real (⋂ j∈S,E j)
  induction S using Finset.induction_on with
  | empty => simp [probReal_univ]
  | @insert j S hj ih =>
    rw [Finset.prod_insert hj,Finset.set_biInter_insert]
    have hU : IsUpperSet (⋂ i∈S,E i) := by
      intro x y hxy hx
      simp only [mem_iInter] at hx ⊢
      exact fun i hi => hup i hxy (hx i hi)
    have hmU : MeasurableSet (⋂ i∈S,E i) := by
      exact S.measurableSet_biInter fun i _ => hmeas i
    have h := AhlbergHoffman.Strict.Percolation.infinitePi_harris
      (fun _ : Site N => μ) (hup j) hU (hmeas j) hmU
    exact (mul_le_mul_of_nonneg_left ih measureReal_nonneg).trans h

#print axioms common_loss_harris
end KpzJumpAudit.FiniteLPP
