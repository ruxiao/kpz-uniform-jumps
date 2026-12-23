import JumpPredictablePermutation
import Mathlib.Data.Fin.Basic

noncomputable section
open MeasureTheory Set
namespace KpzJumpAudit

variable {A : Type*} [MeasurableSpace A] {N : ℕ}

/-- A legal adaptive choice of an unused slot depends only on the
already-read prefix of the current shuffled array. -/
structure PrefixChoice (N : ℕ) (A : Type*) [MeasurableSpace A] where
  choose : Fin N → (Fin N → A) → Fin N
  measurable : ∀ k, Measurable (choose k)
  later : ∀ k ω, k ≤ choose k ω
  depends_prefix : ∀ k ω ω', (∀ i : Fin N, i < k → ω i=ω' i) → choose k ω=choose k ω'

def shuffleStep (D : PrefixChoice N A) (k : Fin N) (ω : Fin N → A) : Fin N → A :=
  fun i => ω (Equiv.swap k (D.choose k ω) i)

theorem shuffleStep_old (D : PrefixChoice N A) (k i : Fin N) (hi : i<k) (ω : Fin N→A) :
    shuffleStep D k ω i=ω i := by
  unfold shuffleStep
  rw [Equiv.swap_apply_of_ne_of_ne]
  · exact ne_of_lt hi
  · exact ne_of_lt (hi.trans_le (D.later k ω))

theorem shuffleStep_read (D : PrefixChoice N A) (k : Fin N) (ω : Fin N→A) :
    shuffleStep D k ω k=ω (D.choose k ω) := by
  simp [shuffleStep]

theorem shuffleStep_preserving (μ : Measure A) [IsProbabilityMeasure μ]
    (D : PrefixChoice N A) (k : Fin N) :
    MeasurePreserving (shuffleStep D k)
      (Measure.pi fun _ : Fin N=>μ) (Measure.pi fun _ : Fin N=>μ) := by
  apply predictable_swap μ k (D.choose k) (D.measurable k)
  intro j ω
  by_cases hj : k≤j
  · have he : D.choose k (fun i=>ω (Equiv.swap k j i))=D.choose k ω := by
      apply D.depends_prefix
      intro i hi
      rw [Equiv.swap_apply_of_ne_of_ne (ne_of_lt hi) (ne_of_lt (hi.trans_le hj))]
    rw [he]
  · constructor
    · intro he
      exact False.elim (hj (he ▸ D.later k _))
    · intro he
      exact False.elim (hj (he ▸ D.later k ω))

/-- Shuffle the first m slots, stopping at the end of the finite array. -/
def adaptiveShuffle (D : PrefixChoice N A) : ℕ → (Fin N→A)→(Fin N→A)
  | 0 => id
  | m+1 => if h : m<N then shuffleStep D ⟨m,h⟩ ∘ adaptiveShuffle D m else adaptiveShuffle D m

theorem adaptiveShuffle_preserving (μ : Measure A) [IsProbabilityMeasure μ]
    (D : PrefixChoice N A) (m : ℕ) :
    MeasurePreserving (adaptiveShuffle D m)
      (Measure.pi fun _ : Fin N=>μ) (Measure.pi fun _ : Fin N=>μ) := by
  induction m with
  | zero => exact MeasurePreserving.id _
  | succ m ih =>
    rw [adaptiveShuffle]
    split
    · exact (shuffleStep_preserving μ D _).comp ih
    · exact ih

theorem adaptiveShuffle_prefix_frozen (D : PrefixChoice N A)
    (m n : ℕ) (hmn : m≤n) (i : Fin N) (hi : i.val<m) (ω : Fin N→A) :
    adaptiveShuffle D n ω i=adaptiveShuffle D m ω i := by
  induction n,hmn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    rw [adaptiveShuffle]
    split
    · rename_i H
      change shuffleStep D ⟨n,H⟩ (adaptiveShuffle D n ω) i=_
      rw [shuffleStep_old D _ i (by change i.val<n;omega)]
      exact ih
    · exact ih

#print axioms shuffleStep_preserving
#print axioms adaptiveShuffle_preserving
#print axioms adaptiveShuffle_prefix_frozen
end KpzJumpAudit
