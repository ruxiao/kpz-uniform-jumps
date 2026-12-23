module

public import LPP.Disjoint.PathsList
public import LPP.Disjoint.Product

/-!
# Disjoint occurrence for countable path families, pp. 42–43

For each index in the pair list, refine the two events into individual
tests with disjoint supports. The product comparison then applies to all
these refined pairs simultaneously. In the two independent environments
we can forget the disjointness requirement.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace LPP.Disjoint.PathFamily

variable (μ : Measure ℝ) [IsProbabilityMeasure μ]

/-- Lemma 3.4, (3.14) for a countable collection of pairs of path families. -/
theorem pair_union_le {κ : Type*} [Countable κ] (A B : κ → PathFamily) :
    (iid μ).real {ω | ∃ k, ω ∈ ((A k).pair (B k)).event} ≤
      ((iid μ).prod (iid μ)).real {z | ∃ k, z.1 ∈ (A k).event ∧ z.2 ∈ (B k).event} := by
  let I := Σ k : κ, {ab : (A k).tests × (B k).tests // Disjoint ab.1.val.sites ab.2.val.sites}
  let a : I → PathTest := fun i => i.2.val.1.val
  let b : I → PathTest := fun i => i.2.val.2.val
  have hd (i : I) : Disjoint (a i).sites (b i).sites := i.2.property
  have hi := term_union_le (fun _ : Site => μ)
    (E := fun i => (a i).event) (F := fun i => (b i).event)
    (fun i => (a i).upper) (fun i => (b i).upper)
    (fun i => (a i).measurable) (fun i => (b i).measurable)
    (fun i => (a i).ignores_or (b i) (hd i))
    (fun i => ⟨(b i).sites, (b i).certifies⟩)
  refine le_trans (measureReal_mono ?_) (hi.trans (measureReal_mono ?_))
  · rintro ω ⟨k, hk⟩
    obtain ⟨u, hu, v, hv, huv, hω, hω'⟩ := (mem_pair_event _ _ _).mp hk
    exact ⟨⟨k, ⟨(⟨u, hu⟩, ⟨v, hv⟩), huv⟩⟩, hω, hω'⟩
  · rintro z ⟨i, hu, hv⟩
    exact ⟨i.1, ⟨a i, i.2.val.1.property, hu⟩, ⟨b i, i.2.val.2.property, hv⟩⟩

theorem pair_le (A B : PathFamily) :
    (iid μ).real (A.pair B).event ≤ (iid μ).real A.event * (iid μ).real B.event := by
  rw [← measureReal_prod_prod]
  have h := pair_union_le μ (fun _ : Unit => A) (fun _ => B)
  refine le_trans (measureReal_mono ?_) (h.trans (measureReal_mono ?_))
  · exact fun _ hω => ⟨(), hω⟩
  · rintro _ ⟨_, hx, hy⟩
    exact ⟨hx, hy⟩

/-- The probability of finding one successful path in every family,
all pairwise disjoint, is bounded by the product of the individual probabilities. -/
theorem list_le (l : List PathFamily) :
    (iid μ).real (listEvent l) ≤ (l.map fun A => (iid μ).real A.event).prod := by
  rw [listEvent_eq]
  induction l with
  | nil =>
    have he : (bundle []).event = univ :=
      eq_univ_of_forall fun _ => ⟨PathTest.trivial, mem_singleton _, mem_univ _⟩
    simp [he]
  | cons A l ih =>
    rw [bundle, List.map_cons, List.prod_cons]
    exact (pair_le μ A (bundle l)).trans (mul_le_mul_of_nonneg_left ih measureReal_nonneg)

end LPP.Disjoint.PathFamily
