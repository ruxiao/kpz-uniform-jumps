import JumpCompetitionRead
import JumpSelectedGap

noncomputable section
open MeasureTheory Set ProbabilityTheory
namespace KpzJumpAudit

variable {N M : ℕ}

/-- The switch vertex is a deterministic function of the exposed
competition array. If it is a genuine right-to-left vertical switch,
the corresponding original coordinate is unused by every previous
read. Thus its weight is proved independently fresh by the adaptive
permutation theorem. Selection measurability and existence of the
switch in the specific optimized path are separate hypotheses. -/
theorem competition_fresh_switch (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (G : ReadGrid N M) (A C : ℤ→Score) (B : ℤ) (hroom : M<N)
    (gap : (Fin N→ℝ)→Fin N) (hgap : Measurable gap)
    (hpre : ∀ z z', (∀ i : Fin N,i.val<M→z i=z' i) → gap z=gap z')
    (hswitch : ∀ z,
      gridBoundary G A C B z (G.raw (gap z)).1 ≤ (G.raw (gap z)).2 ∧
      (G.raw (gap z)).2 < gridBoundary G A C B z ((G.raw (gap z)).1+1)) :
    ∃ F : (Fin N→ℝ)→(Fin N→ℝ),
      MeasurePreserving F (Measure.pi fun _ : Fin N=>μ) (Measure.pi fun _ : Fin N=>μ) ∧
      (∀ ω (k : Fin M), readWeights G (F ω) (G.site k).1 (G.site k).2 =
        ω (gridChoice G A C B k (F ω))) ∧
      (∀ ω,F ω ⟨M,hroom⟩=ω (gap (F ω))) ∧
      IndepFun (fun ω (i : {i : Fin N // i.val<M})=>F ω i.val)
        (fun ω=>ω (gap (F ω))) (Measure.pi fun _ : Fin N=>μ) ∧
      MeasurePreserving (fun ω=>ω (gap (F ω))) (Measure.pi fun _ : Fin N=>μ) μ := by
  let D := competitionSelector G A C B
  let g : GapChoice D :=
    ⟨hroom,gap,hgap,hpre,by
      intro z k hk
      have H := congrArg G.raw hk
      change G.raw (gap z)=G.raw (gridChoice G A C B k z) at H
      rw [gridChoice_addr] at H
      exact (readShift_gap (gridBoundary G A C B z) (G.raw (gap z)).1 (G.raw (gap z)).2
        (hswitch z).1 (hswitch z).2 _ H.symm)⟩
  obtain ⟨F,hF,hread,hg,hind,hlaw⟩ := reveal_with_fresh_gap μ D g
  refine ⟨F,hF,?_,hg,hind,hlaw⟩
  intro ω k
  rw [readWeights_at_site]
  exact hread ω k

#print axioms competition_fresh_switch
end KpzJumpAudit
