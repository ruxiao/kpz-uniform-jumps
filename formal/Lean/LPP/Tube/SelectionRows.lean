module

public import LPP.LowerTail.Window

/-!
# Selection by first and last row, p. 45

A fixed enumeration of the finite family settles ties. Only successful pieces
that outrank a given piece can prevent its selection. For the latest start
these competitors use the same or higher rows, and for the earliest end they
use the same or lower rows.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace LPP.Tube

/-- Membership is unchanged when the field is altered off the indicated rows. -/
def OnRows (P : ℤ → Prop) (A : Set (Site → ℝ)) : Prop :=
  ∀ ⦃ω η : Site → ℝ⦄, (∀ v : Site, P v.2 → ω v = η v) → (ω ∈ A ↔ η ∈ A)

theorem OnRows.mono {P Q : ℤ → Prop} {A : Set (Site → ℝ)} (h : OnRows P A)
    (hp : ∀ z, P z → Q z) : OnRows Q A :=
  fun _ _ he => h (fun v hv => he v (hp v.2 hv))

variable {ι : Type*} [Finite ι] {s t : ι → ℤ} {E : ι → Set (Site → ℝ)}
  {ω : Site → ℝ} {i j : ι}

/-- The second component fixes an enumeration independent of all weights. -/
def priority (s : ι → ℤ) (i : ι) : ℤ ×ₗ ℕ :=
  toLex (s i, (Countable.exists_injective_nat ι).choose i)

theorem priority_injective (s : ι → ℤ) : Function.Injective (priority s) := by
  intro i j h
  exact (Countable.exists_injective_nat ι).choose_spec (congrArg Prod.snd (toLex_inj.mp h))

theorem row_le_of_priority_le (h : priority s i ≤ priority s j) : s i ≤ s j :=
  (Prod.Lex.toLex_le_toLex'.mp h).1

/-- The event that piece `i` wins by latest starting row. -/
def latest (s : ι → ℤ) (E : ι → Set (Site → ℝ)) (i : ι) : Set (Site → ℝ) :=
  {ω | ω ∈ E i ∧ ∀ j, priority s i < priority s j → ω ∉ E j}

/-- Earliest ending row, with the same fixed rule for ties. -/
def earliest (t : ι → ℤ) (E : ι → Set (Site → ℝ)) (i : ι) : Set (Site → ℝ) :=
  latest (fun j => -t j) E i

theorem latest_subset (s : ι → ℤ) (E : ι → Set (Site → ℝ)) (i : ι) :
    latest s E i ⊆ E i := fun _ h => h.1

theorem earliest_subset (t : ι → ℤ) (E : ι → Set (Site → ℝ)) (i : ι) :
    earliest t E i ⊆ E i := fun _ h => h.1

theorem priority_le_of_latest (hi : ω ∈ latest s E i) (hj : ω ∈ E j) :
    priority s j ≤ priority s i := le_of_not_gt fun h => hi.2 j h hj

theorem start_le_of_latest (hi : ω ∈ latest s E i) (hj : ω ∈ E j) :
    s j ≤ s i := row_le_of_priority_le (priority_le_of_latest hi hj)

theorem end_le_of_earliest (hi : ω ∈ earliest t E i) (hj : ω ∈ E j) :
    t i ≤ t j := neg_le_neg_iff.mp (start_le_of_latest (s := fun j => -t j) hi hj)

theorem latest_unique (hi : ω ∈ latest s E i) (hj : ω ∈ latest s E j) : i = j :=
  priority_injective s (le_antisymm (priority_le_of_latest hj hi.1) (priority_le_of_latest hi hj.1))

theorem earliest_unique (hi : ω ∈ earliest t E i) (hj : ω ∈ earliest t E j) : i = j :=
  latest_unique hi hj

theorem existsUnique_latest (s : ι → ℤ) (h : ω ∈ ⋃ i, E i) : ∃! i, ω ∈ latest s E i := by
  classical
  let _ := Fintype.ofFinite ι
  let S := Finset.univ.filter fun i => ω ∈ E i
  have hm (i : ι) : i ∈ S ↔ ω ∈ E i := by simp [S]
  obtain ⟨j, hj⟩ := mem_iUnion.mp h
  obtain ⟨i, hi, hmax⟩ := S.exists_max_image (priority s) ⟨j, (hm j).mpr hj⟩
  have hw : ω ∈ latest s E i :=
    ⟨(hm i).mp hi, fun k hk he => (not_lt.mpr (hmax k ((hm k).mpr he))) hk⟩
  exact ⟨i, hw, fun _ h' => latest_unique h' hw⟩

theorem existsUnique_earliest (t : ι → ℤ) (h : ω ∈ ⋃ i, E i) : ∃! i, ω ∈ earliest t E i :=
  existsUnique_latest (fun i => -t i) h

theorem measurableSet_latest (s : ι → ℤ) (he : ∀ i, MeasurableSet (E i)) (i : ι) :
    MeasurableSet (latest s E i) := by
  simp only [latest, ofPred_and, ofPred_forall]
  refine (he i).inter (MeasurableSet.iInter fun j => ?_)
  exact MeasurableSet.iInter fun _ => (he j).compl

theorem measurableSet_earliest (t : ι → ℤ) (he : ∀ i, MeasurableSet (E i)) (i : ι) :
    MeasurableSet (earliest t E i) := measurableSet_latest _ he i

theorem onRows_latest (hr : ∀ i, OnRows (fun z => s i ≤ z) (E i)) (i : ι) :
    OnRows (fun z => s i ≤ z) (latest s E i) := by
  intro ω η h
  refine and_congr (hr i h) (forall_congr' fun j => imp_congr_right fun hlt => ?_)
  exact not_congr (hr j fun v hv => h v ((row_le_of_priority_le hlt.le).trans hv))

theorem onRows_earliest (hr : ∀ i, OnRows (fun z => z ≤ t i) (E i)) (i : ι) :
    OnRows (fun z => z ≤ t i) (earliest t E i) := by
  intro ω η h
  refine and_congr (hr i h) (forall_congr' fun j => imp_congr_right fun hlt => ?_)
  have hj : t j ≤ t i := neg_le_neg_iff.mp (row_le_of_priority_le (s := fun j => -t j) hlt.le)
  exact not_congr (hr j fun v hv => h v (hv.trans hj))

end LPP.Tube
