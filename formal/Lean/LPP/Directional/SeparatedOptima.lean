module

public import LPP.Directional.EntranceFree
import Mathlib.Tactic.Linarith

/-!
# Free optima from different starting columns, pp. 49–50

At a meeting vertex one may exchange the two remaining paths. Both
exchanged paths are still optimal, since their total score is unchanged.
Uniqueness forces the same terminal. Reversed terminal order would force
a meeting, so the absolute terminal columns are nondecreasing.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace LPP.Directional
open Stationary LowerTail Shape

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {ν : ProbabilityMeasure State}
  {m : ℤ} {hm : 0 < m} {p q : ℝ} {ω : Site → ℝ}

def shiftedTerminal (p q : ℝ) (hm : 0 < m) (i : ℤ) (ω : Site → ℝ) : ℤ :=
  i + (freeTerminal p q hm (translate (i,0) ω) : ℤ)

def shiftedScore (p q : ℝ) (hm : 0 < m) (i : ℤ) (ω : Site → ℝ) : ℝ :=
  freeScore p q hm (translate (i,0) ω)

/-- A simultaneous event, including all starting columns on the bottom row. -/
structure FreeOptima (p q : ℝ) (hm : 0 < m) (ω : Site → ℝ) : Prop where
  dominates : ∀ (i y : ℤ) (a : Path (i,0) (y,m-1)),
    a.rowScore ω p q ≤ shiftedScore p q hm i ω
  attained : ∀ i : ℤ, ∃ a : Path (i,0) (shiftedTerminal p q hm i ω,m-1),
    a.rowScore ω p q = shiftedScore p q hm i ω
  unique : ∀ (i y z : ℤ) (a : Path (i,0) (y,m-1)) (b : Path (i,0) (z,m-1)),
    a.rowScore ω p q = b.rowScore ω p q → y = z

theorem ae_freeOptima (hμ : ConditionB μ) (hp : (∫ x, x ∂μ) < p) (hm : 0 < m) :
    ∀ᵐ ω ∂iid μ, FreeOptima p (price μ p) hm ω := by
  filter_upwards [ae_all_iff.mpr (fun i : ℤ =>
    (iid_translate μ (i,0)).quasiMeasurePreserving.ae (freeScore_spec hμ hp hm).1),
    ae_all_iff.mpr (fun i : ℤ => (iid_translate μ (i,0)).quasiMeasurePreserving.ae
      (freeTerminal_score hμ hp hm)), ae_rowScore_injective hμ p (price μ p)]
      with ω hu hj hi
  constructor
  · intro i y a
    have hy : i ≤ y := a.le.1
    have he : a.rowScore ω p (price μ p) ≤ endpointValue ω p (price μ p) hm hy :=
      a.rowScore_le ..
    rw [endpointValue_at] at he
    refine he.trans ?_
    have h := (free_le_iff (hu i) _).mp le_rfl (y-i).toNat
    simpa only [Int.toNat_of_nonneg (sub_nonneg.mpr hy), shiftedScore] using h
  · intro i
    let J := shiftedTerminal p (price μ p) hm i ω
    have h : ((i,0) : Site) ≤ (J,m-1) :=
      ⟨le_add_of_nonneg_right (Int.natCast_nonneg _), by dsimp; omega⟩
    obtain ⟨a,ha⟩ := exists_optimal_piece ω p (price μ p) h
    refine ⟨a, ha.trans ?_⟩
    change endpointValue ω p (price μ p) hm (show i ≤ J from h.1) = _
    rw [endpointValue_at]
    simpa only [J, shiftedTerminal, shiftedScore, add_sub_cancel_left] using (hj i).symm
  · intro i y z a b he
    exact congrArg (fun u => u.fst.1) (hi _ _ _ a b he)

theorem FreeOptima.eq_of_meet (h : FreeOptima p q hm ω) {i k y z : ℤ}
    {a : Path (i,0) (y,m-1)} {b : Path (k,0) (z,m-1)}
    (ha : a.rowScore ω p q = shiftedScore p q hm i ω)
    (hb : b.rowScore ω p q = shiftedScore p q hm k ω)
    {v : Site} (hva : a.Visits v) (hvb : b.Visits v) :
    y = z := by
  obtain ⟨a',b',he⟩ := Path.exchange_tails hva hvb
  have hs : a'.rowScore ω p q + b'.rowScore ω p q =
      a.rowScore ω p q + b.rowScore ω p q := by
    simp only [Path.rowScore]
    linarith only [(he ω).1]
  exact h.unique i y z a a' (by
    linarith only [hs,ha,hb,h.dominates i z a',h.dominates k y b'])

theorem FreeOptima.monotone (h : FreeOptima p q hm ω) :
    Monotone fun i => shiftedTerminal p q hm i ω := by
  intro i k hik
  obtain ⟨a,ha⟩ := h.attained i
  obtain ⟨b,hb⟩ := h.attained k
  by_contra! hrev
  obtain ⟨v,hva,hvb⟩ := a.meet b ⟨hik,le_rfl⟩ ⟨hrev.le,le_rfl⟩
  exact hrev.ne' (h.eq_of_meet ha hb hva hvb)

theorem ae_shiftedTerminal_monotone (hμ : ConditionB μ) (hp : (∫ x, x ∂μ) < p)
    (hm : 0 < m) :
    ∀ᵐ ω ∂iid μ, Monotone fun i => shiftedTerminal p (price μ p) hm i ω :=
  (ae_freeOptima hμ hp hm).mono fun _ h => h.monotone

theorem ae_optColumn_monotone (hμ : ConditionB μ) (hp : (∫ x, x ∂μ) < p)
    (hν : RecoveringLaw (iidLaw μ) ν) (hm : 0 < m) :
    ∀ᵐ s ∂(ν : Measure State), Monotone fun i => optColumn p (price μ p) hm i s :=
  (hν.weights_preserving (μ := μ) rfl).quasiMeasurePreserving.ae
    (ae_shiftedTerminal_monotone hμ hp hm)

end LPP.Directional
