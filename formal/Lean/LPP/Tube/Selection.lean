module

public import LPP.Tube.SelectionRows

/-!
# Cost of a bad connection after selection, p. 45

Split the field at the selected start, or just above the selected end. Each
selection event is independent of its own connection failure. Summing over
the partition of the success event preserves the failure factor.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace LPP.Tube
open LowerTail

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {ι : Type*} [Finite ι]
  {E B : ι → Set (Site → ℝ)} {s t : ι → ℤ} {δ : ℝ}

/-- Independence across the cut just below row `r`. -/
theorem measureReal_inter_rows (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {A B : Set (Site → ℝ)} {r : ℤ} (ha : MeasurableSet A) (hb : MeasurableSet B)
    (hra : OnRows (fun z => z < r) A) (hrb : OnRows (fun z => r ≤ z) B) :
    (iid μ).real (A ∩ B) = (iid μ).real A * (iid μ).real B := by
  have hj := joinRows_preserving μ r
  have he : joinRows r ⁻¹' (A ∩ B) = A ×ˢ B := by
    ext w
    exact and_congr (hra (fun _ h => ite_eq_left h)) (hrb (fun _ h => ite_eq_right (not_lt.mpr h)))
  rw [← hj.measureReal_preimage (ha.inter hb).nullMeasurableSet, he, measureReal_prod_prod]

/-- The error bound for a partition of the success event. -/
private theorem selection_bad_le {S : ι → Set (Site → ℝ)}
    (hs : ∀ i, MeasurableSet (S i)) (hsub : ∀ i, S i ⊆ E i)
    (hpart : ∀ ⦃ω⦄, ω ∈ ⋃ i, E i → ∃! i, ω ∈ S i)
    (hind : ∀ i, (iid μ).real (S i ∩ B i) = (iid μ).real (B i) * (iid μ).real (S i))
    (hδ : ∀ i, (iid μ).real (B i) ≤ δ) :
    (iid μ).real {ω | ∃ i, ω ∈ S i ∧ ω ∈ B i} ≤ δ * (iid μ).real (⋃ i, E i) := by
  let _ := Fintype.ofFinite ι
  have hu : (⋃ i, S i) = ⋃ i, E i := by
    refine subset_antisymm (iUnion_mono hsub) ?_
    exact fun _ h => mem_iUnion.mpr (hpart h).exists
  have hd : Pairwise (fun i j => Disjoint (S i) (S j)) := by
    intro i j hij
    exact disjoint_left.mpr fun _ hi hj =>
      hij ((hpart (mem_iUnion.mpr ⟨i, hsub i hi⟩)).unique hi hj)
  change (iid μ).real {ω | ∃ i, ω ∈ S i ∩ B i} ≤ _
  rw [ofPred_exists, ← hu, measureReal_iUnion_fintype hd hs, Finset.mul_sum]
  refine (measureReal_iUnion_fintype_le (fun i => S i ∩ B i)).trans ?_
  exact Finset.sum_le_sum fun i _ =>
    (hind i).trans_le (mul_le_mul_of_nonneg_right (hδ i) measureReal_nonneg)

/-- Bad lower connection to the latest successful start. -/
theorem latest_bad_le (he : ∀ i, MeasurableSet (E i))
    (hr : ∀ i, OnRows (fun z => s i ≤ z) (E i))
    (hb : ∀ i, MeasurableSet (B i))
    (hrb : ∀ i, OnRows (fun z => z < s i) (B i))
    (hδ : ∀ i, (iid μ).real (B i) ≤ δ) :
    (iid μ).real {ω | ∃ i, ω ∈ latest s E i ∧ ω ∈ B i} ≤ δ * (iid μ).real (⋃ i, E i) := by
  refine selection_bad_le (measurableSet_latest s he) (latest_subset s E)
    (fun _ h => existsUnique_latest s h) ?_ hδ
  intro i
  rw [inter_comm]
  exact measureReal_inter_rows μ (hb i) (measurableSet_latest s he i)
    (hrb i) (onRows_latest hr i)

/-- Bad upper connection from the earliest successful end. -/
theorem earliest_bad_le (he : ∀ i, MeasurableSet (E i))
    (hr : ∀ i, OnRows (fun z => z ≤ t i) (E i))
    (hb : ∀ i, MeasurableSet (B i))
    (hrb : ∀ i, OnRows (fun z => t i < z) (B i))
    (hδ : ∀ i, (iid μ).real (B i) ≤ δ) :
    (iid μ).real {ω | ∃ i, ω ∈ earliest t E i ∧ ω ∈ B i} ≤ δ * (iid μ).real (⋃ i, E i) := by
  refine selection_bad_le (measurableSet_earliest t he) (earliest_subset t E)
    (fun _ h => existsUnique_earliest t h) ?_ hδ
  intro i
  rw [mul_comm]
  exact measureReal_inter_rows μ (r := t i + 1) (measurableSet_earliest t he i) (hb i)
    ((onRows_earliest hr i).mono (fun _ h => Int.lt_add_one_iff.mpr h))
    ((hrb i).mono (fun _ h => Int.add_one_le_iff.mpr h))

end LPP.Tube
