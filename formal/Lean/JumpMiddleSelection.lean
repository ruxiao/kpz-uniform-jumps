import JumpFirstStop

noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace KpzJumpAudit
variable {ι α J : Type*} [MeasurableSpace α] [Fintype J] [LinearOrder J]

/-- Finite selection all of whose choices read a middle coordinate set.
The successful attachments can use arbitrarily many outer coordinates,
including both earlier and later layers (not a stopping-time argument). -/
theorem first_choice_disjoint_sets (μ : ι → Measure α)
    [∀ i, IsProbabilityMeasure (μ i)] (a : α) (S T : Set ι) (hd : Disjoint S T)
    (E B : J → Set (ι → α)) (C : Set (ι → α)) (p : ℝ)
    (hmE : ∀ j, MeasurableSet (E j)) (hmB : ∀ j, MeasurableSet (B j))
    (hE : ∀ j x y, EqOn x y S → (x ∈ E j ↔ y ∈ E j))
    (hB : ∀ j x y, EqOn x y T → (x ∈ B j ↔ y ∈ B j))
    (hp : ∀ j, p ≤ (Measure.infinitePi μ).real (B j))
    (hC : ∀ j, firstEvent E j ∩ B j ⊆ C) :
    p * (Measure.infinitePi μ).real (⋃ j, E j) ≤ (Measure.infinitePi μ).real C := by
  let M := Measure.infinitePi μ
  let A := firstEvent E
  let F := fun j => A j ∩ B j
  have hdis : Pairwise (fun j k => Disjoint (F j) (F k)) := by
    intro j k hjk
    exact (first_disjoint E hjk).mono inter_subset_left inter_subset_left
  have hmA j : MeasurableSet (A j) := first_measurable E hmE j
  have hprod (j : J) : M.real (F j) = M.real (A j) * M.real (B j) := by
    refine product_events_independent μ a S T hd _ _ (hmA j) (hmB j) ?_ (hB j)
    intro x y he
    change (x ∈ E j ∧ ∀ i < j, x ∉ E i) ↔ (y ∈ E j ∧ ∀ i < j, y ∉ E i)
    exact and_congr (hE j x y he) (forall_congr' fun i => imp_congr_right fun _ => not_congr (hE i x y he))
  have hsum : p * M.real (⋃ j, E j) ≤ M.real (⋃ j, F j) := by
    rw [←first_union E,measureReal_iUnion_fintype (first_disjoint E) hmA,
      measureReal_iUnion_fintype hdis (fun j => (hmA j).inter (hmB j)),Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [hprod]
    exact (mul_comm p _).le.trans (mul_le_mul_of_nonneg_left (hp j) measureReal_nonneg)
  exact hsum.trans (measureReal_mono (iUnion_subset hC))

/-- If full loss has probability at least p, and every selected
attachment succeeds with probability at least 1-ε, then the entire
middle family loses with probability at least p-ε. -/
theorem middle_common_loss (μ : ι → Measure α)
    [∀ i, IsProbabilityMeasure (μ i)] (a : α) (S T : Set ι) (hd : Disjoint S T)
    (E B : J → Set (ι → α)) (L : Set (ι → α)) (p ε : ℝ)
    (hmE : ∀ j, MeasurableSet (E j)) (hmB : ∀ j, MeasurableSet (B j))
    (hmL : MeasurableSet L)
    (hE : ∀ j x y, EqOn x y S → (x ∈ E j ↔ y ∈ E j))
    (hB : ∀ j x y, EqOn x y T → (x ∈ B j ↔ y ∈ B j))
    (he : 0≤ε) (hp : ∀ j, 1-ε ≤ (Measure.infinitePi μ).real (B j))
    (hL : p≤(Measure.infinitePi μ).real L)
    (hC : ∀ j, firstEvent E j ∩ B j ⊆ Lᶜ) :
    p-ε≤(Measure.infinitePi μ).real (⋃ j, E j)ᶜ := by
  let P := Measure.infinitePi μ
  have h := first_choice_disjoint_sets μ a S T hd E B Lᶜ (1-ε) hmE hmB hE hB hp hC
  change (1-ε)*P.real (⋃ j,E j)≤P.real Lᶜ at h
  rw [measureReal_compl hmL,probReal_univ] at h
  change p-ε≤P.real (⋃ j,E j)ᶜ
  rw [measureReal_compl (MeasurableSet.iUnion hmE),probReal_univ]
  have hh := mul_le_mul_of_nonneg_left (measureReal_le_one (μ := P) (s := ⋃ j,E j)) he
  nlinarith only [h,hL,hh]

#print axioms middle_common_loss
end KpzJumpAudit
