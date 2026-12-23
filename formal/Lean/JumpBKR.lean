import LPP.Disjoint.Box
import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.Order.BigOperators.Group.Finset

noncomputable section
open MeasureTheory Set
namespace KpzJumpAudit
open LPP.Disjoint
variable {ι α : Type*} [Fintype ι] [LinearOrder α] [MeasurableSpace α]

/-- On finitely many coordinates, coinitial constant extensions suffice
    to test an increasing Borel event's witness. -/
theorem certified_measurable_coinitial (a : ℕ → α)
    (ha : ∀ y : ι → α, ∃ n, ∀ i, a n ≤ y i)
    {E : Set (ι → α)} (he : IsUpperSet E) (hm : MeasurableSet E)
    (S : Finset ι) : MeasurableSet (certified E S) := by
  classical
  let fill (n : ℕ) (x : ι → α) (i : ι) : α := if i ∈ S then x i else a n
  have hfill (n : ℕ) : Measurable (fill n) := by
    refine Measurable.of_eval fun i => ?_
    by_cases hi : i ∈ S
    · simpa [fill,hi] using (measurable_pi_apply i (X := fun _ : ι => α))
    · simpa [fill,hi] using (measurable_const : Measurable (fun _ : ι → α => a n))
  have hEq : certified E S = ⋂ n : ℕ, (fill n) ⁻¹' E := by
    ext x
    rw [mem_iInter]
    constructor
    · intro hx n
      exact hx (fill n x) fun i hi => by simp [fill,hi]
    · intro hx y hxy
      obtain ⟨n,hn⟩ := ha y
      refine he (a := fill n x) ?_ (hx n)
      intro i
      by_cases hi : i ∈ S
      · simp [fill,hi,hxy i hi]
      · simpa [fill,hi] using hn i
  rw [hEq]
  exact MeasurableSet.iInter fun n => hm.preimage (hfill n)

/-- Full iterated BK bound, not just a deterministic certificate lemma,
    for finite products with measurable increasing events. -/
theorem multiBox_le_prod_coinitial (a : ℕ → α)
    (ha : ∀ y : ι → α, ∃ n, ∀ i, a n ≤ y i)
    (μ : ι → Measure α) [∀ i, IsProbabilityMeasure (μ i)]
    {L : List (Set (ι → α))} (hL : ∀ E ∈ L, IsUpperSet E)
    (hm : ∀ E ∈ L, MeasurableSet E) :
    (Measure.infinitePi μ).real (multiBox L) ≤
      (L.map (Measure.infinitePi μ).real).prod := by
  induction L with
  | nil => simp
  | cons E L ih =>
    obtain ⟨he, hl⟩ := List.forall_mem_cons.mp hL
    obtain ⟨hme, hml⟩ := List.forall_mem_cons.mp hm
    have hmb := measurableSet_multiBox_of_certified
      (fun A hA => certified_measurable_coinitial a ha (hl A hA) (hml A hA))
    rw [List.map_cons,List.prod_cons]
    exact (measureReal_mono (multiBox_cons_subset_box _ _)).trans
      ((box_le_prod_of_certified μ he (isUpperSet_multiBox hl)
        (certified_measurable_coinitial a ha he hme)
        (certified_measurable_coinitial a ha (isUpperSet_multiBox hl) hmb)).trans
        (mul_le_mul_of_nonneg_left (ih hl hml) measureReal_nonneg))

/-- For the order dual of ℝ, an increasing event is an ordinary
    decreasing event. Positive integer constants are coinitial. -/
theorem real_dual_coinitial :
    ∀ y : ι → ℝᵒᵈ, ∃ n : ℕ, ∀ i, (OrderDual.toDual (n:ℝ)) ≤ y i := by
  classical
  intro y
  obtain ⟨n,hn⟩ := exists_nat_ge (∑ i : ι, |OrderDual.ofDual (y i)|)
  refine ⟨n,fun i => ?_⟩
  change OrderDual.ofDual (y i) ≤ (n:ℝ)
  exact (le_abs_self _).trans ((Finset.single_le_sum
    (f := fun j : ι => |OrderDual.ofDual (y j)|)
    (fun j _ => abs_nonneg _) (Finset.mem_univ i)).trans hn)

/-- The precise probabilistic inequality used with repeated bad events.
    Finite arbitrarily distributed independent real coordinates,
    with arbitrary Borel decreasing event. -/
theorem decreasing_event_repeated_BK (μ : ι → Measure ℝᵒᵈ)
    [∀ i, IsProbabilityMeasure (μ i)] {E : Set (ι → ℝᵒᵈ)}
    (he : IsUpperSet E) (hm : MeasurableSet E) (k : ℕ) :
    (Measure.infinitePi μ).real (multiBox (List.replicate k E)) ≤
      ((Measure.infinitePi μ).real E) ^ k := by
  have h := multiBox_le_prod_coinitial (ι := ι) (α := ℝᵒᵈ)
    (fun n => OrderDual.toDual (n:ℝ)) real_dual_coinitial μ
    (L := List.replicate k E)
    (fun A hA => by have h' : A = E := List.eq_of_mem_replicate hA; simpa [h'] using he)
    (fun A hA => by have h' : A = E := List.eq_of_mem_replicate hA; simpa [h'] using hm)
  simpa using h

#print axioms decreasing_event_repeated_BK
end KpzJumpAudit
