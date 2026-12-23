import JumpUniformPositive
import JumpUniformDiagonalIncrement

noncomputable section
open Classical MeasureTheory Set Filter Topology ProbabilityTheory LPP LPP.Shape LPP.Directional LPP.Landscape LPP.LowerTail
namespace KpzJumpAudit

/-- The strictly positive constant in (16.1) is uniform over all directions. -/
theorem uniform_diagonal_variance_positive :
    ∃ c : ℝ, 0<c ∧ ∀ v ∈ Ioo (0:ℝ) 1, ∃ B : BusemannField,
      Measurable B ∧ BusemannLimit uniformWeights v B ∧
      ∀ k : ℕ, 0<k →
        c ≤ horizontalVariance uniformWeights B (k+1)-horizontalVariance uniformWeights B k := by
  obtain ⟨c,hc,H⟩ := uniform_insertion_gain_positive
  refine ⟨c,hc,?_⟩
  intro v hv
  obtain ⟨B,hM,hB,HV⟩ := uniform_diagonal_variance_increase v hv
  refine ⟨B,hM,hB,?_⟩
  intro k hk
  exact (H (deriv (simplex uniformWeights) v)).trans (HV k hk)

theorem uniform_diagonal_variance_lower :
    ∃ c : ℝ, 0<c ∧ ∀ v ∈ Ioo (0:ℝ) 1, ∃ B : BusemannField,
      Measurable B ∧ BusemannLimit uniformWeights v B ∧
      ∀ k : ℕ, 0<k → c*(k-1 : ℝ) ≤ horizontalVariance uniformWeights B k := by
  obtain ⟨c,hc,H⟩ := uniform_diagonal_variance_positive
  refine ⟨c,hc,?_⟩
  intro v hv
  obtain ⟨B,hM,hB,HV⟩ := H v hv
  refine ⟨B,hM,hB,?_⟩
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hzero : k=0
    · subst k
      norm_num
      exact variance_nonneg _ _
    · have hk' : 0<k := Nat.pos_of_ne_zero hzero
      have h := ih hk'
      have h' := HV k hk'
      push_cast
      linarith

#print axioms uniform_diagonal_variance_positive
#print axioms uniform_diagonal_variance_lower
end KpzJumpAudit
