import JumpBKR
import Mathlib.MeasureTheory.Group.Arithmetic

noncomputable section
open MeasureTheory Set
namespace KpzJumpAudit
open LPP.Disjoint
variable {ι P : Type*} [Fintype ι] [Fintype P]

/-- Each allowed path has a finite list of eligible arrival-site segments.
The offset includes the path's deterministic centering plane and s. -/
def badSegments (segs : P → Finset (Finset ι)) (offset : P → Finset ι → ℝ) :
    Set (ι → ℝᵒᵈ) :=
  {x | ∀ p : P, ∃ t ∈ segs p, (∑ i ∈ t, OrderDual.ofDual (x i)) ≤ offset p t}

theorem badSegments_upper (segs : P → Finset (Finset ι)) (offset : P → Finset ι → ℝ) :
    IsUpperSet (badSegments segs offset) := by
  intro x y hxy hx p
  obtain ⟨t,ht,hs⟩ := hx p
  have h (i : ι) : OrderDual.ofDual (y i) ≤ OrderDual.ofDual (x i) := hxy i
  exact ⟨t,ht,(Finset.sum_le_sum (fun i _ => h i)).trans hs⟩

theorem badSegments_measurable (segs : P → Finset (Finset ι)) (offset : P → Finset ι → ℝ) :
    MeasurableSet (badSegments segs offset) := by
  classical
  have h : badSegments segs offset =
      ⋂ p : P, ⋃ t : Finset ι, ⋃ (_ : t ∈ segs p),
        {x | (∑ i ∈ t, OrderDual.ofDual (x i)) ≤ offset p t} := by
    ext x
    simp [badSegments]
  rw [h]
  refine MeasurableSet.iInter fun p => MeasurableSet.iUnion fun t =>
    MeasurableSet.iUnion fun _ => measurableSet_le ?_ measurable_const
  exact Finset.measurable_sum t fun i _ => measurable_pi_apply i

/-- Every path has one bad segment supported wholly inside this band.
Changing all other real coordinates arbitrarily cannot repair the event. -/
theorem band_witness_real (segs : P → Finset (Finset ι)) (offset : P → Finset ι → ℝ)
    (x : ι → ℝᵒᵈ) (band : Finset ι)
    (h : ∀ p : P, ∃ t ∈ segs p, t ⊆ band ∧
      (∑ i ∈ t, OrderDual.ofDual (x i)) ≤ offset p t) :
    Witness (badSegments segs offset) x band := by
  intro y hy p
  obtain ⟨t,ht,htb,hs⟩ := h p
  refine ⟨t,ht,?_⟩
  have he : (∑ i ∈ t, OrderDual.ofDual (y i)) =
      ∑ i ∈ t, OrderDual.ofDual (x i) :=
    Finset.sum_congr rfl fun i hi => congrArg OrderDual.ofDual (hy i (htb hi))
  rw [he]
  exact hs

private theorem disjoint_foldr [DecidableEq ι] (b : Finset ι) (l : List (Finset ι))
    (h : ∀ s ∈ l, Disjoint b s) : Disjoint b (l.foldr (· ∪ ·) ∅) := by
  induction l with
  | nil => simp
  | cons c l ih =>
    rw [List.foldr_cons,Finset.disjoint_union_right]
    exact ⟨h c (by simp),ih (fun s hs => h s (by simp [hs]))⟩

/-- Pairwise disjoint bands carrying witnesses certify repeated occurrence. -/
theorem bands_certify_repeated {E : Set (ι → ℝᵒᵈ)} {x : ι → ℝᵒᵈ}
    (l : List (Finset ι)) (hd : l.Pairwise Disjoint)
    (hw : ∀ band ∈ l, Witness E x band) :
    x ∈ multiBox (List.replicate l.length E) := by
  classical
  refine ⟨l.foldr (· ∪ ·) ∅,?_⟩
  induction l with
  | nil => trivial
  | cons b l ih =>
    rw [List.pairwise_cons] at hd
    simp only [List.length_cons,List.replicate_succ,List.foldr_cons,ListWitness]
    exact ⟨b,l.foldr (· ∪ ·) ∅,Finset.subset_union_left,Finset.subset_union_right,
      disjoint_foldr b l hd.1,hw b (by simp),ih hd.2 (fun s hs => hw s (by simp [hs]))⟩

/-- The real-probability bound on environments admitting k disjoint
    certified bands of bad segments, with no independence between choices. -/
theorem bad_bands_probability (μ : ι → Measure ℝᵒᵈ)
    [∀ i, IsProbabilityMeasure (μ i)] (segs : P → Finset (Finset ι))
    (offset : P → Finset ι → ℝ) (k : ℕ) :
    (Measure.infinitePi μ).real
      {x | ∃ l : List (Finset ι), l.length = k ∧ l.Pairwise Disjoint ∧
        ∀ band ∈ l, ∀ p : P, ∃ t ∈ segs p, t ⊆ band ∧
          (∑ i ∈ t, OrderDual.ofDual (x i)) ≤ offset p t} ≤
      ((Measure.infinitePi μ).real (badSegments segs offset)) ^ k := by
  refine (measureReal_mono ?_).trans (decreasing_event_repeated_BK μ
    (badSegments_upper segs offset) (badSegments_measurable segs offset) k)
  rintro x ⟨l,hl,hd,hw⟩
  rw [← hl]
  exact bands_certify_repeated l hd (fun band hb => band_witness_real segs offset x band (hw band hb))

#print axioms bad_bands_probability
end KpzJumpAudit
