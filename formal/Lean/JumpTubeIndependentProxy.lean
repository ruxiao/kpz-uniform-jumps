import JumpTubeIndependentCount

noncomputable section
open Classical MeasureTheory ProbabilityTheory Set LPP LPP.Stationary
open scoped ENNReal
namespace KpzJumpAudit.FiniteLPP

variable {N p g : ℕ} {K err : ℝ} {Ω : Type*} [MeasurableSpace Ω]

/-- The first selected cell is free. For each later cell an independent
copy is used, with the cost charged to its preceding gap. The regions,
proxy events and bad sets can all depend on the complete selection. -/
def TubeProxySelection (E : Fin N → Set Environment)
    (z : Fin (p+1) → Fin N) (K err : ℝ) : Prop :=
  ∃ (C : Fin p → Set LPP.Site) (G A B : Fin p → Set Environment),
    (Pairwise fun i j => Disjoint (C i) (C j)) ∧
    (∀ j, ∀ ω η : Environment, Set.EqOn ω η (C j) →
      ω ∉ A j → η ∉ B j → ω ∈ E (z j.succ) → η ∈ G j) ∧
    (∀ j, (iid uniformWeights).real (G j) ≤ K / ((tubeGap z j : ℝ)^2)) ∧
    (∀ j, (iid uniformWeights).real (A j) + (iid uniformWeights).real (B j) ≤ err)

theorem TubeProxySelection.prob_le {E : Fin N → Set Environment}
    {z : Fin (p+1) → Fin N} (h : TubeProxySelection E z K err) :
    (iid uniformWeights).real (⋂ i, E (z i)) ≤
      (∏ j, K / ((tubeGap z j : ℝ)^2)) + (p:ℝ)*err := by
  obtain ⟨C, G, A, B, hd, hgood, hg, he⟩ := h
  have hs : (⋂ i, E (z i)) ⊆ ⋂ j : Fin p, E (z j.succ) :=
    fun _ hω => Set.mem_iInter.mpr fun _ => Set.mem_iInter.mp hω _
  refine (measureReal_mono hs).trans ((uniform_tube_event_bound C hd
    (fun j => E (z j.succ)) G A B hgood).trans (add_le_add ?_ ?_))
  · exact Finset.prod_le_prod₀ (fun _ _ => measureReal_nonneg) (fun j _ => hg j)
  · exact (Finset.sum_le_sum (s := Finset.univ) fun j _ => he j).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])

theorem tubeOccupied_of_proxy (E : Fin N → Set Environment) (hg : 0 < g)
    (hK : 0 ≤ K) (he : 0 ≤ err)
    (h : ∀ z : Fin (p+1) → Fin N, StrictMono z → TubeSpaced g z →
      TubeProxySelection E z K err) :
    (iid uniformWeights).real {ω | (p+1)*g ≤ tubeOccupied E ω} ≤
      (N:ℝ) * (2*K/g)^p + (N:ℝ)^(p+1) * (p:ℝ) * err := by
  rw [mul_assoc ((N:ℝ)^(p+1))]
  refine le_trans (tubeOccupied_union_bound _ E hg
    (tubeChain (tubeGapKernel g K)) (tubeChain_nonneg (tubeGapKernel_nonneg hK))
    _ (by positivity) ?_) (add_le_add (tubeGap_sum hK hg N p) le_rfl)
  intro z hz hs
  refine (h z hz hs).prob_le.trans_eq ?_
  congr 1
  exact Finset.prod_congr rfl fun j _ => (ite_eq_left (hs j)).symm

/-- An explicit exponential budget accommodating exponentially many
angular cells. The proxy error is paid only once per selected tube. -/
theorem tube_budget_exponential (hK : 0 ≤ K) (he : 0 ≤ err) (hg : 0 < g)
    (hgK : 2*K*Real.exp 2 ≤ (g:ℝ)) (hN : (N:ℝ) ≤ Real.exp p)
    (herr : err ≤ Real.exp (-((p:ℝ)*(p+3)))) :
    (N:ℝ)*(2*K/g)^p + (N:ℝ)^(p+1)*(p:ℝ)*err ≤ 2 * Real.exp (-(p:ℝ)) := by
  have hr : 2*K/g ≤ Real.exp (-2) := by
    rw [Real.exp_neg, div_le_iff₀ (by positivity : (0:ℝ) < g),
      ← div_eq_inv_mul, le_div_iff₀ (Real.exp_pos _)]
    exact hgK
  have hp : (p:ℝ) ≤ Real.exp p := (le_add_of_nonneg_right zero_le_one).trans
    (Real.add_one_le_exp _)
  rw [two_mul (Real.exp (-(p:ℝ)))]
  refine add_le_add ?_ ?_
  · refine (mul_le_mul hN (pow_le_pow_left₀ (by positivity) hr p)
      (by positivity) (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    ring
  · refine (mul_le_mul (mul_le_mul (pow_le_pow_left₀ (by positivity) hN (p+1)) hp
      (by positivity) (by positivity)) herr he (by positivity)).trans_eq ?_
    rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
    push_cast
    congr 1
    ring

theorem tubeOccupied_exponential (E : Fin N → Set Environment) (hg : 0 < g)
    (hK : 0 ≤ K) (he : 0 ≤ err) (hgK : 2*K*Real.exp 2 ≤ (g:ℝ))
    (hN : (N:ℝ) ≤ Real.exp p) (herr : err ≤ Real.exp (-((p:ℝ)*(p+3))))
    (h : ∀ z : Fin (p+1) → Fin N, StrictMono z → TubeSpaced g z →
      TubeProxySelection E z K err) :
    (iid uniformWeights).real {ω | (p+1)*g ≤ tubeOccupied E ω} ≤ 2 * Real.exp (-(p:ℝ)) :=
  (tubeOccupied_of_proxy E hg hK he h).trans (tube_budget_exponential hK he hg hgK hN herr)

#print axioms TubeProxySelection.prob_le
#print axioms tubeOccupied_of_proxy
#print axioms tubeOccupied_exponential
end KpzJumpAudit.FiniteLPP
