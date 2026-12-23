module

public import LPP.LowerTail.IntervalMax

/-!
# Testing outer connections with the interval maximum

A score crossing the full height from a prescribed interval of starts can
be tested using the free-terminal maximum. The equivalence holds almost
surely because the free score is the real version of a supremum.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace LPP.Tube
open LowerTail Shape

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {m : ℤ} {p : ℝ}

/-- A crossing with score greater than `z`, starting in the given interval. -/
def spanEvent (p q : ℝ) (m : ℤ) (N : ℕ) (d : Site) (z : ℝ) : Set (Site → ℝ) :=
  {ω | ∃ x ∈ Icc d.1 (d.1 + (N : ℤ)), ∃ y : ℤ, ∃ hx : ((x,d.2) : Site) ≤ (y,d.2+m-1),
    z < rowValue ω p q hx}

theorem spanEvent_antitone (p q : ℝ) (m : ℤ) (N : ℕ) (d : Site) :
    Antitone (spanEvent p q m N d) := by
  rintro z w hl ω ⟨x, hx, y, hy, hw⟩
  exact ⟨x, hx, y, hy, hl.trans_lt hw⟩

theorem measurableSet_spanEvent (p q : ℝ) (m : ℤ) (N : ℕ) (d : Site) (z : ℝ) :
    MeasurableSet (spanEvent p q m N d z) := by
  simp only [spanEvent, ofPred_exists, ofPred_and]
  refine MeasurableSet.iUnion fun x => MeasurableSet.inter ?_ (MeasurableSet.iUnion fun y =>
    MeasurableSet.iUnion fun hx => measurableSet_lt measurable_const
      (measurable_rowValue_of_rows (W := id) p q hx (fun v _ _ => measurable_pi_apply v)))
  by_cases h : x ∈ Icc d.1 (d.1 + (N : ℤ)) <;> simp [h]

theorem spanEvent_ae_eq_slabTest (hμ : ConditionB μ) (hp : (∫ x, x ∂μ) < p)
    (hm : 0 < m) (N : ℕ) (d : Site) (z : ℝ) :
    spanEvent p (price μ p) m N d z =ᵐ[iid μ] slabTest p (price μ p) hm N z d := by
  filter_upwards [ae_all_iff.mpr fun x : ℤ =>
    (iid_translate μ (x,d.2)).quasiMeasurePreserving.ae (freeScore_spec hμ hp hm).1] with ω hω
  rw [mem_slabTest_iff]
  constructor
  · rintro ⟨x, hx, y, hy, hw⟩
    refine ⟨x, hx, hw.trans_le ?_⟩
    rw [rowValue_translate ω _ _ hm hy rfl]
    have ht := (free_le_iff (hω x) _).mp le_rfl (y - x).toNat
    simpa only [Int.toNat_of_nonneg (sub_nonneg.mpr (show x ≤ y from hy.1))] using ht
  · rintro ⟨x, hx, hw⟩
    obtain ⟨i, hi⟩ := not_forall.mp (mt (free_le_iff (hω x) z).mpr (not_le.mpr hw))
    have hy : ((x,d.2) : Site) ≤ (x + (i : ℤ), d.2+m-1) :=
      ⟨by dsimp; omega, by dsimp; omega⟩
    refine ⟨x, hx, x + i, hy, ?_⟩
    rw [rowValue_translate ω _ _ hm hy rfl]
    simpa only [add_sub_cancel_left] using lt_of_not_ge hi

theorem span_le (hμ : ConditionB μ) (hp : (∫ x, x ∂μ) < p)
    (hm : 0 < m) (N : ℕ) (d : Site) (z : ℝ) :
    (iid μ).real (spanEvent p (price μ p) m N d z) ≤
      (iid μ).real (slabTest p (price μ p) hm N z d) :=
  (congrArg ENNReal.toReal (measure_congr (spanEvent_ae_eq_slabTest hμ hp hm N d z))).le

end LPP.Tube
