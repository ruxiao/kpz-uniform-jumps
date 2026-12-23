module

public import LPP.Directional.Barrier

/-!
# Simultaneous boundary estimate, p. 49

The countable supremum defines the random variable `Yε`. It is finite
almost surely, with the same tail bound as the strict exceedance event.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter Topology
open scoped ENNReal

namespace LPP.Directional
open Stationary

variable {ν : ProbabilityMeasure State} {p q P c C A ε z : ℝ} {m j : ℤ} {w : ℕ}

def extendedBarrier (p q : ℝ) (m j : ℤ) (w : ℕ) (A ε : ℝ) (s : State) : ℝ≥0∞ :=
  ⨆ y : ℤ, ENNReal.ofReal (|boundaryScore p q m j y s| / A - ε * |(y : ℝ) - j| / w)

def barrier (p q : ℝ) (m j : ℤ) (w : ℕ) (A ε : ℝ) (s : State) : ℝ :=
  (extendedBarrier p q m j w A ε s).toReal

theorem measurable_barrier (p q : ℝ) (m j : ℤ) (w : ℕ) (A ε : ℝ) :
    Measurable (barrier p q m j w A ε) := by
  refine Measurable.ennreal_toReal (Measurable.iSup fun y => ?_)
  exact (((continuous_abs.measurable.comp (measurable_boundaryScore p q m j y)).div_const _).sub
    measurable_const).ennreal_ofReal

theorem barrier_nonneg (p q : ℝ) (m j : ℤ) (w : ℕ) (A ε : ℝ) (s : State) :
    0 ≤ barrier p q m j w A ε s := ENNReal.toReal_nonneg

theorem mem_barrierEvent_iff (hz : 0 ≤ z) (s : State) :
    s ∈ barrierEvent p q m j w A ε z ↔
      ENNReal.ofReal z < extendedBarrier p q m j w A ε s := by
  simp only [barrierEvent, mem_ofPred_eq, extendedBarrier, lt_iSup_iff,
    ENNReal.ofReal_lt_ofReal_iff_of_nonneg hz]

structure BarrierControl (ν : ProbabilityMeasure State) (p q : ℝ) (m j : ℤ) (w : ℕ)
    (A ε c C : ℝ) : Prop where
  finite : ∀ᵐ s ∂(ν : Measure State), extendedBarrier p q m j w A ε s ≠ ∞
  dominates : ∀ᵐ s ∂(ν : Measure State), ∀ y : ℤ,
    |boundaryScore p q m j y s| / A - ε * |(y : ℝ) - j| / w ≤ barrier p q m j w A ε s
  tail : ∀ z : ℝ, 0 ≤ z →
    (ν : Measure State).real {s | z < barrier p q m j w A ε s} ≤ C * exp (-c * √z)

theorem barrierControl_of_tail (hc : 0 < c)
    (ht : ∀ z : ℝ, 0 ≤ z →
      (ν : Measure State).real (barrierEvent p q m j w A ε z) ≤ C * exp (-c * √z)) :
    BarrierControl ν p q m j w A ε c C := by
  have hf : ∀ᵐ s ∂(ν : Measure State), extendedBarrier p q m j w A ε s ≠ ∞ := by
    rw [ae_iff, ← measureReal_eq_zero_iff]
    have he : Tendsto (fun z : ℝ => C * exp (-c * √z)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, neg_mul, mul_zero] using
        (tendsto_const_nhds (x := C)).mul
          (Real.tendsto_exp_neg_atTop_nhds_zero.comp (Real.tendsto_sqrt_atTop.const_mul_atTop hc))
    refine le_antisymm (ge_of_tendsto he ?_) measureReal_nonneg
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with z hz
    refine (measureReal_mono ?_).trans (ht z hz)
    intro s hs
    rw [mem_barrierEvent_iff hz, not_not.mp hs]
    exact ENNReal.ofReal_lt_top
  refine ⟨hf, ?_, ?_⟩
  · filter_upwards [hf] with s hs y
    refine (ENNReal.ofReal_le_ofReal_iff (barrier_nonneg ..)).mp ?_
    rw [barrier, ENNReal.ofReal_toReal hs]
    exact le_iSup (fun i : ℤ => ENNReal.ofReal
      (|boundaryScore p q m j i s| / A - ε * |(i : ℝ) - j| / w)) y
  · intro z hz
    refine (measureReal_mono ?_).trans (ht z hz)
    intro s hs
    exact (mem_barrierEvent_iff hz s).mpr (((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hz).mpr
      (show z < barrier p q m j w A ε s from hs)).trans_le ENNReal.ofReal_toReal_le)

theorem uniform_barrierControl (p₁ : ℝ) (hε : 0 < ε) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ {ν : ProbabilityMeasure State}, (∀ z, ν.map (shift z) = ν) →
      ∀ {p : ℝ}, HorizontalMoments ν p (horizontalConstant (p + 1)) →
      0 ≤ p → p ≤ p₁ →
      ∀ (q : ℝ) (m j : ℤ) {w : ℕ}, 0 < w → ∀ {A : ℝ}, √(w : ℝ) ≤ A →
        BarrierControl ν p q m j w A ε c C := by
  obtain ⟨c, C, hc, hC, ht⟩ := uniform_barrier p₁ hε
  refine ⟨c, C, hc, hC, ?_⟩
  intro ν hs p hh hp hp₁ q m j w hw A hA
  exact barrierControl_of_tail hc (fun _ hz => ht hs hh hp hp₁ q m j hw hA hz)

end LPP.Directional
