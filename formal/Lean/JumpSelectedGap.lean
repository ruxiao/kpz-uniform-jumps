import JumpPartialReveal

noncomputable section
open MeasureTheory Set ProbabilityTheory
namespace KpzJumpAudit
variable {A : Type*} [MeasurableSpace A] {N M : ℕ}

structure GapChoice (D : PartialSelector N M A) where
  room : M<N
  gap : (Fin N→A)→Fin N
  measurable : Measurable gap
  depends_prefix : ∀ ω ω', (∀ i : Fin N,i.val < M→ω i=ω' i)→gap ω=gap ω'
  unused : ∀ ω k, gap ω≠D.desired k ω

def appendGap (D : PartialSelector N M A) (G : GapChoice D) :
    PartialSelector N (M+1) A where
  bound := Nat.succ_le_of_lt G.room
  desired k ω := if h : k.val < M then D.desired ⟨k.val,h⟩ ω else G.gap ω
  measurable k := by split; exact D.measurable _; exact G.measurable
  depends_prefix k ω ω' h := by
    split
    · exact D.depends_prefix _ ω ω' h
    · rename_i hk
      exact G.depends_prefix ω ω' (fun i hi=>h i (by omega))
  distinct ω := by
    intro i j H
    dsimp only at H
    by_cases hi : i.val < M <;> by_cases hj : j.val < M
    · rw [dite_eq_left hi,dite_eq_left hj] at H
      apply Fin.ext
      exact congrArg (fun k : Fin M => k.val) (D.distinct ω H)
    · rw [dite_eq_left hi,dite_eq_right hj] at H
      exact False.elim (G.unused ω _ H.symm)
    · rw [dite_eq_right hi,dite_eq_left hj] at H
      exact False.elim (G.unused ω _ H)
    · apply Fin.ext
      have h₁ := i.isLt
      have h₂ := j.isLt
      omega

/-- Appending a data-selected unused original index leaves its value
independent of the entire read history and with its original law.
The proof realizes the enlarged reveal as an iid permutation: no
conditioning on the event of a particular selected gap is omitted. -/
theorem reveal_with_fresh_gap (μ : Measure A) [IsProbabilityMeasure μ]
    (D : PartialSelector N M A) (G : GapChoice D) :
    ∃ F : (Fin N→A)→(Fin N→A),
      MeasurePreserving F (Measure.pi fun _ : Fin N=>μ) (Measure.pi fun _ : Fin N=>μ) ∧
      (∀ ω (i : Fin M), F ω ⟨i.val,lt_of_lt_of_le i.isLt D.bound⟩=ω (D.desired i (F ω))) ∧
      (∀ ω,F ω ⟨M,G.room⟩=ω (G.gap (F ω))) ∧
      IndepFun (fun ω (i : {i : Fin N // i.val < M})=>F ω i.val)
        (fun ω=>ω (G.gap (F ω))) (Measure.pi fun _ : Fin N=>μ) ∧
      MeasurePreserving (fun ω=>ω (G.gap (F ω))) (Measure.pi fun _ : Fin N=>μ) μ := by
  let D' := appendGap D G
  let P := Measure.pi fun _ : Fin N=>μ
  let F := adaptiveShuffle (originalPrefixChoice (extendPartial D')) N
  let k : Fin N := ⟨M,G.room⟩
  have hF := partial_reveal_preserving μ D'
  have hprefix (ω : Fin N→A) (i : Fin M) :
      F ω ⟨i.val,lt_of_lt_of_le i.isLt D.bound⟩=ω (D.desired i (F ω)) := by
    have H := partial_reveal_spec D' ω (⟨i.val,by have := i.isLt;omega⟩ : Fin (M+1))
    change _=ω (if h : i.val < M then D.desired ⟨i.val,h⟩ (F ω) else G.gap (F ω)) at H
    rw [dite_eq_left i.isLt] at H
    exact H
  have hgap (ω : Fin N→A) : F ω k=ω (G.gap (F ω)) := by
    have H := partial_reveal_spec D' ω (⟨M,by omega⟩ : Fin (M+1))
    change F ω k=ω (if h : M < M then D.desired ⟨M,h⟩ (F ω) else G.gap (F ω)) at H
    rw [dite_eq_right (lt_irrefl M)] at H
    exact H
  obtain ⟨hi,hm⟩ := adaptiveShuffle_iid μ (originalPrefixChoice (extendPartial D')) N
  let S := {i : Fin N | i.val < M}
  let T := ({k}:Set (Fin N))
  have hdis : Disjoint S T := by
    rw [Set.disjoint_left]
    intro i hi hj
    change i.val < M at hi
    simp only [T,mem_singleton_iff] at hj
    subst i
    exact (lt_irrefl M) hi
  have H := hi.indepFun_set S T hdis (fun i=>(hm i).measurable)
  have H' := H.comp measurable_id (measurable_pi_apply (⟨k,by simp [T]⟩ : T))
  change IndepFun (fun ω (i : {i : Fin N // i.val < M})=>F ω i.val) (fun ω=>F ω k) P at H'
  have hfg : (fun ω=>F ω k)=(fun ω=>ω (G.gap (F ω))) := funext hgap
  rw [hfg] at H'
  have HK := hm k
  change MeasurePreserving (fun ω=>F ω k) P μ at HK
  rw [hfg] at HK
  exact ⟨F,hF,hprefix,hgap,H',HK⟩

#print axioms reveal_with_fresh_gap
end KpzJumpAudit
