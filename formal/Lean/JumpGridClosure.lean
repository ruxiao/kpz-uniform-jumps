import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import JumpNestedGridLocalFinite
import JumpGridChangeCount

noncomputable section
open Classical MeasureTheory Set Filter Topology
open scoped ENNReal
namespace KpzJumpAudit

variable {Ω α : Type*} [MeasurableSpace Ω]

/-- Counting distinct values of finitely many random variables is measurable,
including on samples where the order could fail. -/
theorem measurable_grid_card (s : Finset α) (U : α → Ω → ℝ) (hU : ∀ i, Measurable (U i)) :
    Measurable fun ω => (s.image fun i => U i ω).card := by
  induction s using Finset.induction_on with
  | empty => simp [measurable_const]
  | @insert a s _ ih =>
    have hm : MeasurableSet {ω | U a ω ∈ s.image (fun i => U i ω)} := by
      have he : {ω | U a ω ∈ s.image (fun i => U i ω)} =
          ⋃ i ∈ (s : Set α), {ω | U i ω = U a ω} := by
        ext ω
        simp
      rw [he]
      exact MeasurableSet.biUnion s.countable_toSet fun i _ => measurableSet_eq_fun (hU i) (hU a)
    simp only [Finset.image_insert, Finset.card_insert_eq_ite]
    exact Measurable.ite hm ih (ih.add measurable_const)

variable [LinearOrder α]

/-- The adjacent change identity in expectation, without demanding joint
measurability of an uncountably indexed process. -/
theorem grid_card_expectation (μ : Measure Ω) [IsProbabilityMeasure μ]
    (U : α → Ω → ℝ) (hU : ∀ i, Measurable (U i))
    (ho : ∀ i j, i ≤ j → ∀ᵐ ω ∂μ, U i ω ≤ U j ω)
    (z : ℕ → α) (hz : Monotone z) (n : ℕ) :
    (∫⁻ ω, (((Finset.range (n+1)).image fun j => U (z j) ω).card : ℝ≥0∞) ∂μ) =
      ENNReal.ofReal (∑ j ∈ Finset.range n, μ.real {ω | U (z j) ω ≠ U (z (j+1)) ω}) + 1 := by
  let A := fun j => {ω | U (z j) ω ≠ U (z (j+1)) ω}
  have hm : ∀ j, MeasurableSet (A j) :=
    fun j => (measurableSet_eq_fun (hU (z j)) (hU (z (j+1)))).compl
  have hmz : ∀ᵐ ω ∂μ, Monotone (fun j => U (z j) ω) := by
    unfold Monotone
    exact ae_all_iff.mpr fun i => ae_all_iff.mpr fun j =>
      ae_all_iff.mpr fun hij => ho _ _ (hz hij)
  let Z : ℕ → Ω → ℝ≥0∞ := fun j => (A j).indicator 1
  have hmZ : ∀ j, Measurable (Z j) := fun j => measurable_const.indicator (hm j)
  calc
    _ = ∫⁻ ω, (∑ j ∈ Finset.range n, Z j ω) + 1 ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [hmz] with ω hω
      rw [grid_change_count _ hω, Finset.card_filter]
      simp [Z, A, Set.indicator]
    _ = _ := by
      rw [lintegral_add_right _ measurable_const,
          lintegral_finsetSum _ (fun j _ => hmZ j),
          ENNReal.ofReal_sum_of_nonneg (fun _ _ => measureReal_nonneg)]
      simp only [Z, lintegral_indicator_one (hm _), ofReal_measureReal (measure_ne_top μ _), lintegral_const,
        measure_univ, mul_one]
      rfl

/-- Ordering a nonempty finite set, then repeating its last element. -/
theorem grid_sorted_cover (s : Finset α) (hs : s.Nonempty) :
    ∃ z : ℕ → α, Monotone z ∧ s ⊆ (Finset.range (s.card + 1)).image z := by
  have hpos := Finset.card_pos.mpr hs
  let k : ℕ → Fin s.card := fun i => ⟨min i (s.card - 1), by omega⟩
  have hk : Monotone k := fun _ _ h => Fin.mk_le_mk.mpr (min_le_min h le_rfl)
  refine ⟨fun i => s.orderEmbOfFin rfl (k i), (s.orderEmbOfFin rfl).monotone.comp hk, ?_⟩
  intro x hx
  have hmem : x ∈ Set.range (s.orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]
    exact hx
  obtain ⟨i, rfl⟩ := hmem
  have hki : k i = i := Fin.ext (min_eq_left (by omega))
  exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), by rw [hki]⟩

/-- A uniform bound on the expected numbers of adjacent changes on
finite monotone grids gives a finite range on any countable mesh.
The underlying random variables are always sampled in the same environment. -/
theorem countable_grid_finite_range (μ : Measure Ω) [IsProbabilityMeasure μ]
    (U : α → Ω → ℝ) (hU : ∀ i, Measurable (U i))
    (ho : ∀ i j, i ≤ j → ∀ᵐ ω ∂μ, U i ω ≤ U j ω)
    (C : ℝ) (hC : ∀ (n : ℕ) (z : ℕ → α), Monotone z →
      ∑ j ∈ Finset.range n, μ.real {ω | U (z j) ω ≠ U (z (j+1)) ω} ≤ C)
    (w : ℕ → α) :
    ∀ᵐ ω ∂μ, (Set.range fun i => U (w i) ω).Finite := by
  let s := fun n => (Finset.range (n+1)).image w
  let V := fun n ω => (s n).image (fun i => U i ω)
  have hv : ∀ ω, Monotone (fun n => (V n ω : Set ℝ)) := by
    intro ω _ _ h
    exact Finset.image_subset_image (Finset.image_subset_image (Finset.range_mono (Nat.succ_le_succ h)))
  have he : ∀ n, (∫⁻ ω, ((V n ω).card : ℝ≥0∞) ∂μ) ≤ ENNReal.ofReal C + 1 := by
    intro n
    obtain ⟨z, hz, hs⟩ := grid_sorted_cover (s n)
      (Finset.Nonempty.image (f := w) ⟨n, Finset.mem_range.mpr (by omega)⟩)
    refine le_trans ?_ ((grid_card_expectation μ U hU ho z hz (s n).card).trans_le
      (add_le_add_left (ENNReal.ofReal_le_ofReal (hC _ _ hz)) _))
    apply lintegral_mono
    intro ω
    have hsub := Finset.image_subset_image (f := fun i => U i ω) hs
    rw [Finset.image_image (f := z)] at hsub
    exact Nat.cast_le.mpr (Finset.card_le_card hsub)
  have hfin := nested_grid_local_finite μ (fun n ω => (V n ω : Set ℝ))
    (fun n ω => (V n ω).card) (fun n => measurable_grid_card (s n) U hU) hv
    (fun _ _ => Set.encard_coe_eq_coe_finsetCard _) _ (by finiteness) he
  filter_upwards [hfin] with ω hω
  obtain ⟨S, hS, hsub, _⟩ := hω
  apply hS.subset
  rintro _ ⟨j, rfl⟩
  apply hsub j
  exact Finset.mem_image.mpr ⟨w j, Finset.mem_image.mpr
    ⟨j, Finset.mem_range.mpr (Nat.lt_succ_self _), rfl⟩, rfl⟩

#print axioms grid_card_expectation
#print axioms countable_grid_finite_range
end KpzJumpAudit
