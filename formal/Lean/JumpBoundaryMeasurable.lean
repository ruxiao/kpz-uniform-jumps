import JumpBoundaryPredictable
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

noncomputable section
open Classical
open MeasureTheory Set
namespace KpzJumpAudit

/-- Reachability is deterministic; it does not depend on the weights. -/
def reaches (A : ℤ→Score) : ℕ→ℤ→Prop
  | 0,x => A x ≠ ⊥
  | n+1,x => reaches A n (x-1) ∨ reaches A n x

def realScores (A : ℤ→Score) (w : ℕ→ℤ→ℝ) : ℕ→ℤ→ℝ
  | 0,x => (A x).unbotD 0
  | n+1,x => if reaches A n (x-1) then
       if reaches A n x then max (realScores A w n (x-1)+w n (x-1)) (realScores A w n x+w n x)
       else realScores A w n (x-1)+w n (x-1)
    else if reaches A n x then realScores A w n x+w n x else 0

theorem evolveScores_repr (A : ℤ→Score) (w : ℕ→ℤ→ℝ) (n : ℕ) (x : ℤ) :
    evolveScores A w n x=if reaches A n x then (realScores A w n x:Score) else ⊥ := by
  induction n generalizing x with
  | zero =>
    rw [evolveScores,realScores]
    by_cases h : reaches A 0 x
    · rw [if_pos h]
      change A x≠⊥ at h
      rcases (WithBot.unbotD_eq_iff (d:=0) (x:=A x) (y:=(A x).unbotD 0)).mp rfl with H|H
      · exact H
      · exact False.elim (h H.1)
    · rw [if_neg h]
      change ¬ A x≠⊥ at h
      exact not_ne_iff.mp h
  | succ n ih =>
    simp only [evolveScores,departureStep,reaches,realScores]
    rw [ih (x-1), ih x]
    by_cases hl : reaches A n (x-1) <;> by_cases hr : reaches A n x <;>
      simp [hl,hr,WithBot.coe_add,WithBot.coe_max]

/-- The real representatives of the scores are measurable functions
of a countable array of real weights. Unreachable scores are handled
by a deterministic predicate, rather than a fake finite value. -/
theorem realScores_measurable {Ω : Type*} [MeasurableSpace Ω]
    (A : ℤ→Score) (w : Ω→ℕ→ℤ→ℝ)
    (hw : ∀ n x,Measurable (fun ω=>w ω n x)) (n : ℕ) (x : ℤ) :
    Measurable (fun ω=>realScores A (w ω) n x) := by
  induction n generalizing x with
  |zero=>exact measurable_const
  |succ n ih =>
    simp only [realScores]
    by_cases hl : reaches A n (x-1) <;> by_cases hr : reaches A n x
    · simp only [if_pos hl,if_pos hr]
      exact ((ih _).add (hw n _)).max ((ih _).add (hw n _))
    · simp only [if_pos hl,if_neg hr]
      exact (ih _).add (hw n _)
    · simp only [if_neg hl,if_pos hr]
      exact (ih _).add (hw n _)
    · simp only [if_neg hl,if_neg hr]
      exact measurable_const

theorem competition_lt_measurable {Ω : Type*} [MeasurableSpace Ω]
    (A C : ℤ→Score) (w : Ω→ℕ→ℤ→ℝ)
    (hw : ∀ n x,Measurable (fun ω=>w ω n x)) (n : ℕ) (x : ℤ) :
    MeasurableSet {ω | evolveScores A (w ω) n x < evolveScores C (w ω) n x} := by
  simp_rw [evolveScores_repr]
  by_cases ha : reaches A n x <;> by_cases hc : reaches C n x
  · simp only [if_pos ha,if_pos hc,WithBot.coe_lt_coe]
    exact measurableSet_lt (realScores_measurable A w hw n x) (realScores_measurable C w hw n x)
  · simp [ha,hc]
  · simp [ha,hc]
  · simp [ha,hc]

theorem evolveBoundary_measurable {Ω : Type*} [MeasurableSpace Ω]
    (A C : ℤ→Score) (w : Ω→ℕ→ℤ→ℝ) (B : ℤ)
    (hw : ∀ n x,Measurable (fun ω=>w ω n x)) (n : ℕ) :
    Measurable (fun ω=>evolveBoundary A C (w ω) B n) := by
  induction n with
  |zero =>exact measurable_const
  |succ n ih =>
    let b := fun ω=>evolveBoundary A C (w ω) B n
    have hE : MeasurableSet {ω | departureStep (w ω n) (evolveScores A (w ω) n) (b ω) <
        departureStep (w ω n) (evolveScores C (w ω) n) (b ω)} := by
      have he : {ω | departureStep (w ω n) (evolveScores A (w ω) n) (b ω) <
        departureStep (w ω n) (evolveScores C (w ω) n) (b ω)} =
        ⋃ x : ℤ, {ω | b ω=x} ∩ {ω | evolveScores A (w ω) (n+1) x < evolveScores C (w ω) (n+1) x} := by
        ext ω
        simp only [mem_setOf_eq,mem_iUnion,mem_inter_iff]
        constructor
        · intro H;exact ⟨b ω,rfl,H⟩
        · rintro ⟨x,hx,H⟩;rw [hx];exact H
      rw [he]
      exact MeasurableSet.iUnion fun x => (ih (measurableSet_singleton x)).inter
        (competition_lt_measurable A C w hw (n+1) x)
    simp only [evolveBoundary,boundaryNext]
    exact Measurable.ite hE ih (ih.add measurable_const)

#print axioms evolveScores_repr
#print axioms evolveBoundary_measurable
end KpzJumpAudit
