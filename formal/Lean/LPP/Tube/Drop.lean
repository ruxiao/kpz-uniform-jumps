module

public import LPP.Tube.Outside
public import LPP.Tube.Span
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A halving level of the tube maximum, pp. 45–46 -/

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace LPP.Tube
open LowerTail Shape

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {m : ℤ} {w K : ℕ}
  {p P ν γ D a A C h : ℝ}

/-- The threshold yields a path from a short interval on the lower outer
row to the upper outer row with probability at least 1/800. -/
theorem OuterRows.drop_span (o : OuterRows μ p m ν w K a A 0 C)
    (hμ : ConditionB μ) (ha : 0 < A) (hc : 0 < C) (hw : 0 < w) (hD : 1 ≤ D)
    (hl : (iid μ).real (above (pieces (tube m ν γ D w)) p (price μ p) h) ∈ Icc (1/200) (1/100))
    (hd : (iid μ).real (above (pieces (tube m ν γ D w)) p (price μ p) (3*h/2)) ≤
      (iid μ).real (above (pieces (tube m ν γ D w)) p (price μ p) h) / 2) :
    ∃ b : ℤ, ∃ N : ℕ, (N:ℝ) + 1 ≤ 4*D*w ∧ 1/800 ≤
      (iid μ).real (spanEvent p (price μ p) ((2*(K:ℤ)+2)*m) N
        (b,-(K*m)) (h/2-32*C*A)) := by
  let E := pieces (tube m ν γ D w)
  have hs := o.connect hμ ha (show 0 < 16*C by positivity) (E := E)
    (γ := γ) (D := D) (Subset.rfl) h (3*h/2)
    (fun b => position ν b.val.start) (fun b => position ν b.val.finish)
    (by simp) (by simp)
  have hp := selection_mass hl (show C/(16*C) ≤ 1/16 by
    apply le_of_eq; field_simp) hd hs
  obtain ⟨b,N,hN,hb⟩ := tube_lowerOuterColumn_interval m ν γ K a hD hw
  refine ⟨b,N,hN,hp.trans (measureReal_mono ?_)⟩
  rintro ω ⟨s,t,k,hst⟩
  have hbs := hb _ (s.property _ s.val.path.visits_start)
  let x := lowerOuterColumn (position ν s.val.start) K a
  let y := upperOuterColumn (position ν t.val.finish) m ν K a
  have hey : -(K*m) + (2*(K:ℤ)+2)*m-1 = (2+(K:ℤ))*m-1 := by ring
  refine ⟨x,hbs,y,?_⟩
  simp only [hey]
  refine ⟨k, ?_⟩
  exact lt_of_eq_of_lt (by ring : h/2-32*C*A = 2*h-3*h/2-2*(16*C*A)) hst

theorem span_threshold_bound (hμ : ConditionB μ) (hp : (∫ t, t ∂μ) < p)
    (hpP : p ≤ P) {hm : 0 < m} {V t : ℝ}
    (hv : costScale μ p hm ≤ V) (hw : 0 < w) (hw' : w ≤ widthAt μ p hm V)
    (hD : 1 ≤ D) {N : ℕ} (hn : (N:ℝ)+1 ≤ 4*D*w) {d : Site}
    (ht : 1/800 ≤ (iid μ).real (spanEvent p (price μ p) m N d t)) :
    t ≤ (10000 * (8 * testScale μ P ^ 2)) * Real.sqrt D * V := by
  have hV := (costScale_pos hμ hp hm).trans_le hv
  let z := t/V
  let L := 8 * testScale μ P ^ 2
  have hL : 1 ≤ L := by
    dsimp [L]
    nlinarith only [testScale_lower hμ P]
  have hz : z ≤ 10000 * L * Real.sqrt D := by
    rcases le_total z 1 with hz | hz
    · have hs := Real.one_le_sqrt.mpr hD
      exact hz.trans (one_le_mul_of_one_le_of_one_le (by linarith) hs)
    · have hmax := ht.trans (span_le hμ hp hm N d t)
      have ht' : t = z * V := (div_mul_cancel₀ t hV.ne').symm
      rw [ht'] at hmax
      exact tube_scale_bound (zero_lt_one.trans_le hz) hL hD hw hw' hn
        (hmax.trans (start_interval_bound hμ hp hpP hv hz N d))
  exact (div_le_iff₀ hV).mp hz

end LPP.Tube
