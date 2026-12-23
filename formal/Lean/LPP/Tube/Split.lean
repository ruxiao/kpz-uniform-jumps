module

public import LPP.Tube.Basic
public import LPP.Shape.Support
import LPP.Paths.Influence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Splitting a high-scoring piece in a tube, p. 45

Walk backwards from the end until a suffix first scores above the threshold.
The suffix overshoots by at most one, and the edge omitted between the pieces
costs at most the absolute difference of the two prices. Applying Lemma 3.4
to the two disjoint vertex sets gives the recurrence preceding (3.19).
-/

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace LPP.Tube

variable {x u v y : Site} {ω : Site → ℝ} {p q z B : ℝ}

/-- A single additional vertex and edge increase the score by at most one. -/
theorem rowScore_cons_le (hw : ∀ t, ω t ≤ 1) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (e : Step u v) (b : Path v y) :
    (Path.cons e b).rowScore ω p q ≤ b.rowScore ω p q + 1 := by
  simp only [Path.rowScore, Path.departure_cons]
  rcases e with rfl | rfl <;>
    simp only [east, north, Int.cast_add, Int.cast_one] <;>
    linarith only [hw u, hp, hq]

/-- The exact discrepancy at an omitted edge. The second case is the
horizontal edge, for which the row is counted twice. -/
theorem rowScore_cut (ω : Site → ℝ) (p q : ℝ) (a : Path x u) (e : Step u v) (b : Path v y) :
    (a.append (Path.cons e b)).rowScore ω p q - a.rowScore ω p q - b.rowScore ω p q =
      if v = north u then 0 else q - p := by
  simp only [Path.rowScore, Path.departure_append, Path.departure_cons]
  rcases e with rfl | rfl
  · have h : east u ≠ north u := by simp [east, north]
    rw [ite_eq_right h]
    simp only [east, Int.cast_add, Int.cast_one]
    ring
  · rw [ite_eq_left rfl]
    simp only [north, Int.cast_add, Int.cast_one]
    ring

/-- A nonempty suffix can be cut off with overshoot at most one. -/
theorem exists_suffix (hw : ∀ t, ω t ≤ 1) (hp : 0 ≤ p) (hq : 0 ≤ q) (hz : 0 ≤ z)
    (c : Path x y) (h : z + 1 < c.rowScore ω p q) :
    ∃ (u v : Site) (a : Path x u) (e : Step u v) (b : Path v y),
      c = a.append (Path.cons e b) ∧ z < b.rowScore ω p q ∧ b.rowScore ω p q ≤ z + 1 := by
  induction c with
  | nil x =>
    simp only [Path.rowScore, Path.departure_nil] at h
    exfalso
    linarith only [h, hw x, hq, hz]
  | @cons x t y e c ih =>
    rcases le_or_gt (c.rowScore ω p q) (z + 1) with ht | ht
    · exact ⟨x, t, Path.nil x, e, c, rfl,
        lt_of_add_lt_add_right (h.trans_le (rowScore_cons_le hw hp hq e c)), ht⟩
    obtain ⟨u, v, a, f, b, rfl, hs⟩ := ih ht
    exact ⟨u, v, Path.cons e a, f, b, rfl, hs⟩

/-- The two scores after the split both exceed the lower threshold. -/
theorem exists_cut (hw : ∀ t, ω t ≤ 1) (hp : 0 ≤ p) (hq : 0 ≤ q) (hz : 0 ≤ z)
    (hB : 1 + |p - q| ≤ B) (c : Path x y) (h : 2*z + B < c.rowScore ω p q) :
    ∃ (u v : Site) (a : Path x u) (e : Step u v) (b : Path v y),
      c = a.append (Path.cons e b) ∧ z < a.rowScore ω p q ∧ z < b.rowScore ω p q := by
  have h₀ : z + 1 < c.rowScore ω p q := by linarith only [h, hz, hB, abs_nonneg (p-q)]
  obtain ⟨u, v, a, e, b, rfl, hb, htop⟩ := exists_suffix hw hp hq hz c h₀
  refine ⟨u, v, a, e, b, rfl, ?_, hb⟩
  have hcut := rowScore_cut ω p q a e b
  split at hcut
  · linarith only [h, hcut, htop, hB, abs_nonneg (p-q)]
  · linarith only [h, hcut, htop, hB, neg_le_abs (p-q)]

theorem separate_of_step (a : Path x u) (e : Step u v) (b : Path v y) :
    (⟨x, u, a⟩ : Piece).separate ⟨v, y, b⟩ := by
  rintro t ⟨_, r, _⟩ ⟨l, _, _⟩
  exact e.lt.not_ge (l.le.trans r.le)

theorem mem_twoAbove_of_mem_above {A : Set Piece} (hA : ClosedUnderCut A)
    (hw : ∀ t, ω t ≤ 1) (hp : 0 ≤ p) (hq : 0 ≤ q) (hz : 0 ≤ z)
    (hB : 1 + |p - q| ≤ B) (h : ω ∈ above A p q (2*z + B)) :
    ω ∈ twoAbove A p q z := by
  obtain ⟨⟨x, y, c⟩, hc, hgt⟩ := h
  obtain ⟨u, v, a, e, b, rfl, ha, hb⟩ := exists_cut hw hp hq hz hB c hgt
  obtain ⟨hal, hbr⟩ := hA a e b hc
  exact ⟨_, hal, _, hbr, separate_of_step a e b, ha, hb⟩

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

/-- The BK recurrence for any family closed under cutting. -/
theorem above_recurrence (hμ : ConditionB μ) {A : Set Piece} (hA : ClosedUnderCut A)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hz : 0 ≤ z) (hB : 1 + |p - q| ≤ B) :
    (iid μ).real (above A p q (2*z + B)) ≤ ((iid μ).real (above A p q z)) ^ 2 := by
  refine le_trans ?_ (twoAbove_le μ A p q z)
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [hμ.ae_weights] with ω hw
  exact mem_twoAbove_of_mem_above hA (fun t => (hw t).2) hp hq hz hB

open Shape

/-- Page 45, for the actual supporting prices in an arbitrary region. -/
theorem above_pieces_recurrence (hμ : ConditionB μ) (S : Set Site)
    (hp : (∫ t, t ∂μ) < p) (hz : 0 ≤ z) (hB : 1 + |p - price μ p| ≤ B) :
    (iid μ).real (above (pieces S) p (price μ p) (2*z + B)) ≤
      ((iid μ).real (above (pieces S) p (price μ p) z)) ^ 2 := by
  have hp' := ((realShape_mem hμ (z := (1, 0)) ⟨zero_le_one, le_rfl⟩).1.trans_eq
    (realShape_unit hμ)).trans hp.le
  have hq : 0 ≤ price μ p := by
    have hl := le_price hμ hp (x := 0) le_rfl
    rw [mul_zero, sub_zero] at hl
    exact ((realShape_mem hμ (z := (0, 1)) ⟨le_rfl, zero_le_one⟩).1).trans hl
  exact above_recurrence hμ (pieces_closedUnderCut S) hp' hq hz hB

end LPP.Tube
