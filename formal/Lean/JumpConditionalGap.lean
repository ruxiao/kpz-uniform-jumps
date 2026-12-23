import JumpCompetitionFreshGap

noncomputable section
open Classical MeasureTheory Set ProbabilityTheory
namespace KpzJumpAudit

variable {A : Type*} [MeasurableSpace A] {N M : ℕ}

theorem exists_unused_index (f : Fin M→Fin N) (h : M<N) :
    ∃ j : Fin N, ∀ k, j≠f k := by
  by_contra! H
  have hs : Function.Surjective f := fun j=>by obtain ⟨k,hk⟩ := H j;exact ⟨k,hk.symm⟩
  have hc := Fintype.card_le_of_surjective f hs
  simp only [Fintype.card_fin] at hc
  omega

def fallbackIndex (h : M<N) (f : Fin M→Fin N) : Fin N :=
  Classical.choose (exists_unused_index f h)

theorem fallbackIndex_unused (h : M<N) (f : Fin M→Fin N) (k : Fin M) :
    fallbackIndex h f≠f k := Classical.choose_spec (exists_unused_index f h) k

/-- If a special gap exists only on a history-measurable event, choose
an arbitrary unused original coordinate on its complement. The
resulting random coordinate is still fresh; one must not condition
the entire array on the branch of the switching event. -/
def conditionalGap (D : PartialSelector N M A) (h : M<N) (E : Set (Fin N→A))
    (hE : MeasurableSet E)
    (hEp : ∀ z z', (∀ i : Fin N,i.val<M→z i=z' i)→(z∈E↔z'∈E))
    (gap : (Fin N→A)→Fin N) (hgap : Measurable gap)
    (hpre : ∀ z z', (∀ i : Fin N,i.val<M→z i=z' i)→gap z=gap z')
    (hunused : ∀ z∈E,∀ k,gap z≠D.desired k z) : GapChoice D where
  room := h
  gap z := if z∈E then gap z else fallbackIndex h (fun k=>D.desired k z)
  measurable := by
    have H : Measurable (fallbackIndex h : (Fin M→Fin N)→Fin N) := measurable_of_finite _
    exact Measurable.ite hE hgap (H.comp (measurable_pi_iff.mpr D.measurable))
  depends_prefix z z' hp := by
    have hEq : (fun k=>D.desired k z)=(fun k=>D.desired k z') := by
      funext k
      exact D.depends_prefix k z z' (fun i hi=>hp i (by have := k.isLt;omega))
    by_cases hz : z∈E
    · rw [if_pos hz,if_pos ((hEp z z' hp).mp hz),hpre z z' hp]
    · rw [if_neg hz,if_neg (fun H=>hz ((hEp z z' hp).mpr H)),hEq]
  unused z k := by
    split
    · rename_i hz
      exact hunused z hz k
    · exact fallbackIndex_unused h _ k

theorem conditionalGap_on (D : PartialSelector N M A) (h : M<N) (E : Set (Fin N→A))
    (hE : MeasurableSet E)
    (hEp : ∀ z z', (∀ i : Fin N,i.val<M→z i=z' i)→(z∈E↔z'∈E))
    (gap : (Fin N→A)→Fin N) (hgap : Measurable gap)
    (hpre : ∀ z z', (∀ i : Fin N,i.val<M→z i=z' i)→gap z=gap z')
    (hunused : ∀ z∈E,∀ k,gap z≠D.desired k z) (z : Fin N→A) (hz : z∈E) :
    (conditionalGap D h E hE hEp gap hgap hpre hunused).gap z=gap z := by
  unfold conditionalGap
  exact if_pos hz

#print axioms conditionalGap_on
end KpzJumpAudit
