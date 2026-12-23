import JumpTubeGridSumDef

noncomputable section
open Classical MeasureTheory Set LPP.Stationary LPP.Profile LPP.Landscape
namespace KpzJumpAudit.FiniteLPP

private theorem tube_origin_cone (F : ℤ → Row) (k : ℕ) :
    -(k:ℤ) ≤ backTrace F k 0 0 ∧ backTrace F k 0 0 ≤ 0 := by
  induction k with
  | zero => simp [backTrace]
  | succ k ih =>
    rw [backTrace_succ_last]
    unfold rowParent
    split <;> omega

private theorem tube_original_birth {B C : BusemannField} {k : ℕ} {ω : Environment}
    (h : ω ∈ receivedBirth B C k) :
    let F := fun t => H t (actualTiltState B ω)
    let G := fun t => H t (actualTiltState C ω)
    pairBirth F G (-(k:ℤ)) (backTrace F k 0 0) := by
  obtain ⟨hc, hn⟩ := receivedBirth_trace h
  rw [backTrace_succ_last, backTrace_succ_last, ← hc k le_rfl, zero_sub] at hn
  exact hn

variable {a b Bm : ℝ} (f : ∀ d : Icc a b, UniformTilt Bm d)
    {J : Type} [Fintype J] (lo hi : J → Icc a b)
    (hord : ∀ j, lo j ≤ hi j)
    (hdis : ∀ i j, i ≠ j → hi i ≤ lo j ∨ hi j ≤ lo i)

include hord hdis

/-- At depth k all received changes inject into the k+1 possible
origin ancestors. The injection uses exclusivity at each birth site. -/
theorem tubeGrid_received_card :
    ∀ᵐ ω ∂LPP.iid LPP.uniformWeights, ∀ k : ℕ,
      (Finset.univ.filter fun j => ω ∈ receivedBirth (f (lo j)).B (f (hi j)).B k).card ≤ k+1 := by
  let F := fun j t ω => (f (lo j)).profile t ω
  let G := fun j t ω => (f (hi j)).profile t ω
  let E := fun i ω t x => pairBirth (fun u => F i u ω) (fun u => G i u ω) t x
  have hp (i j : J) (h : hi i ≤ lo j) :
      ∀ᵐ ω ∂LPP.iid LPP.uniformWeights, ∀ t x, ¬ (E i ω t x ∧ E j ω t x) :=
    ordered_tilt_births_disjoint _ _ _ _ (hord i) h (hord j) _ _ _ _
      (f (lo i)).buse (f (hi i)).buse (f (lo j)).buse (f (hi j)).buse
  have hu : ∀ᵐ ω ∂LPP.iid LPP.uniformWeights, ∀ i j : J, ∀ t x,
      E i ω t x → E j ω t x → i = j := by
    refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
    by_cases h : i = j
    · exact ae_of_all _ fun _ _ _ _ _ => h
    rcases hdis i j h with h'|h'
    · filter_upwards [hp i j h'] with ω he t x hi hj
      exact (he t x ⟨hi,hj⟩).elim
    · filter_upwards [hp j i h'] with ω he t x hi hj
      exact (he t x ⟨hj,hi⟩).elim
  filter_upwards [hu] with ω hw k
  let x := fun j => backTrace (fun t => F j t ω) k 0 0
  have hcard : (Finset.Icc (-(k:ℤ)) 0).card = k+1 := by rw [Int.card_Icc]; omega
  refine le_trans ?_ hcard.le
  apply Finset.card_le_card_of_injOn x
  · exact fun j _ => Finset.mem_Icc.mpr (tube_origin_cone _ _)
  · intro i hi' j hj' he
    have hb : E i ω (-(k:ℤ)) (x i) := tube_original_birth (Finset.mem_filter.mp hi').2
    rw [he] at hb
    exact hw i j _ _ hb (tube_original_birth (Finset.mem_filter.mp hj').2)

/-- The four initial layers contribute at most 1+2+3+4 changes. -/
theorem tubeGrid_early_card :
    ∀ᵐ ω ∂LPP.iid LPP.uniformWeights,
      (Finset.univ.filter fun j => ω ∈ ageWindow (f (lo j)).B (f (hi j)).B 0 4).card ≤ 10 := by
  filter_upwards [tubeGrid_received_card f lo hi hord hdis] with ω hw
  let R := fun k => Finset.univ.filter fun j =>
    ω ∈ receivedBirth (f (lo j)).B (f (hi j)).B k
  have hsum : (∑ k ∈ Finset.range 4, (k+1)) = 10 := by decide
  refine le_trans (Finset.card_le_card ?_) (Finset.card_biUnion_le.trans
    ((Finset.sum_le_sum (s := Finset.range 4) (f := fun k => (R k).card) (fun k _ => hw k)).trans_eq hsum))
  intro j hj
  obtain ⟨k, hk, h⟩ := mem_iUnion₂.mp (Finset.mem_filter.mp hj).2
  exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩

#print axioms tubeGrid_received_card
#print axioms tubeGrid_early_card
end KpzJumpAudit.FiniteLPP
