import JumpTubeIndependentApply

noncomputable section
open Classical MeasureTheory ProbabilityTheory Set LPP LPP.Stationary
open scoped ENNReal
namespace KpzJumpAudit.FiniteLPP

variable {N p g : ℕ} {K err : ℝ}

/-- Selections hitting an empty cell contribute zero to the union bound
and therefore require no geometric information about their tubes. -/
theorem tubeOccupied_of_proxy_nonempty (E : Fin N → Set Environment) (hg : 0 < g)
    (hK : 0 ≤ K) (he : 0 ≤ err)
    (h : ∀ z : Fin (p+1) → Fin N, StrictMono z → TubeSpaced g z → (∀ i, (E (z i)).Nonempty) →
      TubeProxySelection E z K err) :
    (iid uniformWeights).real {ω | (p+1)*g ≤ tubeOccupied E ω} ≤
      (N:ℝ) * (2*K/g)^p + (N:ℝ)^(p+1) * (p:ℝ) * err := by
  rw [mul_assoc ((N:ℝ)^(p+1))]
  refine le_trans (tubeOccupied_union_bound _ E hg
    (tubeChain (tubeGapKernel g K)) (tubeChain_nonneg (tubeGapKernel_nonneg hK))
    _ (by positivity) ?_) (add_le_add (tubeGap_sum hK hg N p) le_rfl)
  intro z hz hs
  by_cases hn : ∀ i, (E (z i)).Nonempty
  · refine (h z hz hs hn).prob_le.trans_eq ?_
    congr 1
    exact Finset.prod_congr rfl fun j _ => (ite_eq_left (hs j)).symm
  · have hempty : (⋂ i, E (z i)) = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro ω hω
      exact hn fun i => ⟨ω, Set.mem_iInter.mp hω i⟩
    rw [hempty, measureReal_empty]
    exact add_nonneg (tubeChain_nonneg (tubeGapKernel_nonneg hK) z) (by positivity)

theorem tube_sum_exponential_nonempty (V : Fin N → Environment → ℕ) (E : Fin N → Set Environment)
    (hE : ∀ᵐ ω ∂iid uniformWeights, ∀ i, 0 < V i ω → ω ∈ E i)
    {L : ℝ} (hL : 0 < L)
    (hmax : ∀ i, (iid uniformWeights).real {ω | L < (V i ω : ℝ)} ≤ Real.exp (-2*p))
    (hg : 0 < g) (hK : 0 ≤ K) (he : 0 ≤ err) (hgK : 2*K*Real.exp 2 ≤ (g:ℝ))
    (hN : (N:ℝ) ≤ Real.exp p) (herr : err ≤ Real.exp (-((p:ℝ)*(p+3))))
    (h : ∀ z : Fin (p+1) → Fin N, StrictMono z → TubeSpaced g z → (∀ i, (E (z i)).Nonempty) →
      TubeProxySelection E z K err) :
    (iid uniformWeights).real
      {ω | (((p+1)*g:ℕ) : ℝ)*L ≤ ∑ i, (V i ω : ℝ)} ≤ 3 * Real.exp (-(p:ℝ)) := by
  refine (tube_sum_tail _ V E hE hL _
    ((tubeOccupied_of_proxy_nonempty E hg hK he h).trans
      (tube_budget_exponential hK he hg hgK hN herr)) hmax).trans ?_
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right hN (Real.exp_pos _).le)).trans_eq ?_
  rw [← Real.exp_add, show (p:ℝ) + -2*p = -(p:ℝ) by ring]
  ring

#print axioms tubeOccupied_of_proxy_nonempty
#print axioms tube_sum_exponential_nonempty
end KpzJumpAudit.FiniteLPP
