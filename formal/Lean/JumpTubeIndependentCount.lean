import JumpTubeIndependentSum

noncomputable section
open Classical MeasureTheory ProbabilityTheory Set LPP LPP.Stationary
open scoped ENNReal
namespace KpzJumpAudit.FiniteLPP

variable {N p g : ℕ}

private theorem tube_rank_gap {m : ℕ} (e : Fin m ↪o Fin N) (i g : ℕ)
    (hi : i < m) (h : i+g < m) :
    (e ⟨i, hi⟩).val + g ≤ (e ⟨i+g, h⟩).val := by
  induction g with
  | zero => simp
  | succ g ih =>
    have h' : i+g < m := by omega
    have hlt : (e ⟨i+g, h'⟩).val < (e ⟨i+(g+1), h⟩).val :=
      e.strictMono (Fin.mk_lt_mk.mpr (by omega))
    have := ih h'
    omega

/-- Sampling every g-th element of the sorted occupied set yields an
ordered selection with all index gaps at least g. -/
theorem tube_spaced_selection (s : Finset (Fin N)) (hg : 0 < g)
    (hs : (p+1)*g ≤ s.card) :
    ∃ z : Fin (p+1) → Fin N, StrictMono z ∧ TubeSpaced g z ∧ ∀ i, z i ∈ s := by
  let e := s.orderEmbOfFin rfl
  have hk (i : Fin (p+1)) : i.val*g < s.card :=
    (Nat.mul_lt_mul_of_pos_right i.isLt hg).trans_le hs
  let z := fun i : Fin (p+1) => e ⟨i.val*g, hk i⟩
  have hz : TubeSpaced g z := by
    intro j
    let k := j.val*g
    have h₀ : k < s.card := hk j.castSucc
    have h₁ : k+g < s.card := by
      simpa only [k, Fin.val_succ, Nat.succ_mul] using hk j.succ
    have he : z j.succ = e ⟨k+g, h₁⟩ := by
      unfold z
      congr 1
      exact Fin.ext (by simp [k, Nat.succ_mul])
    unfold tubeGap
    rw [he]
    have h := tube_rank_gap e k g h₀ h₁
    change g ≤ (e ⟨k+g, h₁⟩).val - (e ⟨k, h₀⟩).val
    omega
  exact ⟨z, hz.strictMono hg, hz, fun _ => s.orderEmbOfFin_mem _ _⟩

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The number of occupied angular cells, defined pointwise even if the
individual events are only controlled by outer probabilities. -/
def tubeOccupied (E : Fin N → Set Ω) (ω : Ω) : ℕ :=
  (Finset.univ.filter fun i => ω ∈ E i).card

theorem tubeOccupied_measurable (E : Fin N → Set Ω) (hE : ∀ i, MeasurableSet (E i)) :
    Measurable (tubeOccupied E) := by
  unfold tubeOccupied
  simp only [Finset.card_filter]
  exact Finset.measurable_sum _ fun i _ =>
    Measurable.ite (hE i) measurable_const measurable_const

/-- A union bound with a general nonnegative kernel budget. No
independence of the occupancy events is assumed. -/
theorem tubeOccupied_union_bound (μ : Measure Ω) [IsFiniteMeasure μ]
    (E : Fin N → Set Ω) (hg : 0 < g) (w : (Fin (p+1) → Fin N) → ℝ)
    (hw : ∀ z, 0 ≤ w z) (err : ℝ) (he : 0 ≤ err)
    (h : ∀ z : Fin (p+1) → Fin N, StrictMono z → TubeSpaced g z →
      μ.real (⋂ i, E (z i)) ≤ w z + err) :
    μ.real {ω | (p+1)*g ≤ tubeOccupied E ω} ≤
      (∑ z, w z) + (N:ℝ)^(p+1) * err := by
  let A := fun z : Fin (p+1) → Fin N =>
    if TubeSpaced g z then ⋂ i, E (z i) else ∅
  have hs : {ω | (p+1)*g ≤ tubeOccupied E ω} ⊆ ⋃ z, A z := by
    intro ω hω
    obtain ⟨z, _, hz, hn⟩ := tube_spaced_selection
      (Finset.univ.filter fun i => ω ∈ E i) hg (p := p) hω
    refine Set.mem_iUnion.mpr ⟨z, ?_⟩
    rw [show A z = ⋂ i, E (z i) from ite_eq_left hz]
    exact Set.mem_iInter.mpr fun i => (Finset.mem_filter.mp (hn i)).2
  refine (measureReal_mono hs).trans ((measureReal_iUnion_fintype_le A).trans ?_)
  calc
    _ ≤ ∑ z, (w z + err) := by
      apply Finset.sum_le_sum
      intro z _
      unfold A
      split
      · next hz => exact h z (hz.strictMono hg) hz
      · simp only [measureReal_empty]
        exact add_nonneg (hw z) he
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
        Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]

/-- Occupancy estimate for p+1 separated angular tubes. Only the
adjacent gaps appear in the hypothesis. -/
theorem tubeOccupied_bound (μ : Measure Ω) [IsFiniteMeasure μ]
    (E : Fin N → Set Ω) (hg : 0 < g) {K err : ℝ} (hK : 0 ≤ K) (he : 0 ≤ err)
    (h : ∀ z : Fin (p+1) → Fin N, StrictMono z → TubeSpaced g z →
      μ.real (⋂ i, E (z i)) ≤
        (∏ j : Fin p, K / ((tubeGap z j : ℝ)^2)) + ((p+1:ℕ) : ℝ) * err) :
    μ.real {ω | (p+1)*g ≤ tubeOccupied E ω} ≤
      (N:ℝ) * (2*K/g)^p + (N:ℝ)^(p+1) * ((p+1:ℕ) : ℝ) * err := by
  rw [mul_assoc ((N:ℝ)^(p+1))]
  refine le_trans (tubeOccupied_union_bound μ E hg
    (tubeChain (tubeGapKernel g K)) (tubeChain_nonneg (tubeGapKernel_nonneg hK))
    _ (by positivity) ?_) (add_le_add (tubeGap_sum hK hg N p) le_rfl)
  intro z hz hs
  refine (h z hz hs).trans_eq ?_
  congr 1
  exact Finset.prod_congr rfl fun j _ => (ite_eq_left (hs j)).symm

#print axioms tube_spaced_selection
#print axioms tubeOccupied_union_bound
#print axioms tubeOccupied_bound
end KpzJumpAudit.FiniteLPP
