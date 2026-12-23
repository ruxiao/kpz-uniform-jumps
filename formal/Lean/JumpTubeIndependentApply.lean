import JumpTubeIndependentProxy

noncomputable section
open Classical MeasureTheory ProbabilityTheory Set LPP LPP.Stationary
open scoped ENNReal
namespace KpzJumpAudit.FiniteLPP

variable {N p g : ℕ} {K err : ℝ}

/-- Independent resampling for a sequence follows from a construction
for each ordered pair. The predicate R may keep extra geometric data,
such as the time where the new tube begins. -/
theorem tubeProxySelection_of_pairs (E : Fin N → Set Environment)
    (R : Fin N → Fin N → Set LPP.Site → Prop)
    (hd : ∀ i j k l, i < j → j ≤ k → k < l → ∀ C D, R i j C → R k l D → Disjoint C D)
    (hp : ∀ i j : Fin N, i < j → g ≤ j.val - i.val →
      ∃ (C : Set LPP.Site) (G A B : Set Environment), R i j C ∧
        (∀ ω η : Environment, Set.EqOn ω η C →
          ω ∉ A → η ∉ B → ω ∈ E j → η ∈ G) ∧
        (iid uniformWeights).real G ≤ K / (((j.val - i.val : ℕ) : ℝ)^2) ∧
        (iid uniformWeights).real A + (iid uniformWeights).real B ≤ err)
    (z : Fin (p+1) → Fin N) (hz : StrictMono z) (hs : TubeSpaced g z) :
    TubeProxySelection E z K err := by
  have hlt (j : Fin p) : z j.castSucc < z j.succ := hz Fin.castSucc_lt_succ
  choose C G A B hc hgood hG herr using fun j => hp _ _ (hlt j) (hs j)
  refine ⟨C, G, A, B, ?_, hgood, hG, herr⟩
  have hdis (i j : Fin p) (h : i < j) : Disjoint (C i) (C j) :=
    hd _ _ _ _ (hlt i) (hz.monotone (show i.succ ≤ j.castSucc from h)) (hlt j)
      _ _ (hc i) (hc j)
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact hdis i j h
  · exact (hdis j i h).symm

variable {Ω : Type*} [MeasurableSpace Ω]

/-- To bound the total count it suffices to bound the number of
occupied cells and the maximum individual count. The events can be
larger than the exact occupation events. -/
theorem tube_sum_tail (μ : Measure Ω) [IsFiniteMeasure μ] (V : Fin N → Ω → ℕ)
    (E : Fin N → Set Ω) (hE : ∀ᵐ ω ∂μ, ∀ i, 0 < V i ω → ω ∈ E i)
    {L D ε : ℝ} (hL : 0 < L) (r : ℕ)
    (hocc : μ.real {ω | r ≤ tubeOccupied E ω} ≤ D)
    (hmax : ∀ i, μ.real {ω | L < (V i ω : ℝ)} ≤ ε) :
    μ.real {ω | (r:ℝ)*L ≤ ∑ i, (V i ω : ℝ)} ≤ D + (N:ℝ)*ε := by
  let M := fun i => {ω | L < (V i ω : ℝ)}
  have hs : {ω | (r:ℝ)*L ≤ ∑ i, (V i ω : ℝ)} ≤ᵐ[μ]
      {ω | r ≤ tubeOccupied E ω} ∪ ⋃ i, M i := by
    filter_upwards [hE] with ω hw hω
    by_cases h : ω ∈ ⋃ i, M i
    · exact Or.inr h
    have hV (i : Fin N) : (V i ω : ℝ) ≤ if ω ∈ E i then L else 0 := by
      split
      · exact le_of_not_gt fun hi => h (Set.mem_iUnion.mpr ⟨i, hi⟩)
      · next hi =>
        have hv : V i ω = 0 := Nat.eq_zero_of_not_pos fun h' => hi (hw i h')
        simp [hv]
    have hsum : (r:ℝ)*L ≤ (tubeOccupied E ω : ℝ)*L := by
      refine (show (r:ℝ)*L ≤ ∑ i, (V i ω : ℝ) from hω).trans
        ((Finset.sum_le_sum (fun i _ => hV i)).trans_eq ?_)
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rfl
    exact Or.inl (Nat.cast_le (α := ℝ) |>.mp ((mul_le_mul_iff_left₀ hL).mp hsum))
  refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hs)).trans ((measureReal_union_le _ _).trans
    (add_le_add hocc ((measureReal_iUnion_fintype_le M).trans ?_)))
  exact (Finset.sum_le_sum (s := Finset.univ) fun i _ => hmax i).trans_eq
    (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])

/-- The resulting total count costs at most three exponential tails
when the per-cell estimate is valid at the doubled exponent. -/
theorem tube_sum_exponential (V : Fin N → Environment → ℕ) (E : Fin N → Set Environment)
    (hE : ∀ᵐ ω ∂iid uniformWeights, ∀ i, 0 < V i ω → ω ∈ E i)
    {L : ℝ} (hL : 0 < L)
    (hmax : ∀ i, (iid uniformWeights).real {ω | L < (V i ω : ℝ)} ≤ Real.exp (-2*p))
    (hg : 0 < g) (hK : 0 ≤ K) (he : 0 ≤ err) (hgK : 2*K*Real.exp 2 ≤ (g:ℝ))
    (hN : (N:ℝ) ≤ Real.exp p) (herr : err ≤ Real.exp (-((p:ℝ)*(p+3))))
    (h : ∀ z : Fin (p+1) → Fin N, StrictMono z → TubeSpaced g z →
      TubeProxySelection E z K err) :
    (iid uniformWeights).real
      {ω | (((p+1)*g:ℕ) : ℝ)*L ≤ ∑ i, (V i ω : ℝ)} ≤ 3 * Real.exp (-(p:ℝ)) := by
  refine (tube_sum_tail _ V E hE hL _
    (tubeOccupied_exponential E hg hK he hgK hN herr h) hmax).trans ?_
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right hN (Real.exp_pos _).le)).trans_eq ?_
  rw [← Real.exp_add, show (p:ℝ) + -2*p = -(p:ℝ) by ring]
  ring

#print axioms tubeProxySelection_of_pairs
#print axioms tube_sum_tail
#print axioms tube_sum_exponential
end KpzJumpAudit.FiniteLPP
