module

public import LPP.Profile.MomentBasic

/-! # Moments of the pinned profile on arbitrary finite sets, p. 52 -/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace LPP.Profile
open Stationary Directional Shape

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {ν : ProbabilityMeasure State}
  {p C r : ℝ} {k : ℕ} {S : Finset ℤ}
variable (hmax : MaxBound μ p ν C)
include hmax

/-- The estimate has the same constant for all finite sets in the block
of radius `k`, and for all time layers and all centers `j`. -/
theorem eLpNorm_blockMax (t j : ℤ) (hS : ∀ i ∈ S, |i - j| ≤ (k : ℤ)) (hr : 1 ≤ r) :
    eLpNorm (blockMax (Shape.slope μ p) j S ∘ pinned t) (ENNReal.ofReal r) (ν : Measure State) ≤
      ENNReal.ofReal (C * r * Real.sqrt k) := by
  refine (eLpNorm_mono_real
    ((measurable_blockMax ..).comp (measurable_pinned t)).aestronglyMeasurable ?_).trans
    (hmax (-(site j t)) (1,-1) (Or.inr (Or.inr rfl)) r hr k)
  intro s
  rw [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg (blockMax_nonneg ..)]
  exact blockMax_le_centeredMax p (price μ p) t j hS s

theorem eLpNorm_blockMax_law (j : ℤ) (hS : ∀ i ∈ S, |i - j| ≤ (k : ℤ)) (hr : 1 ≤ r) :
    eLpNorm (blockMax (Shape.slope μ p) j S) (ENNReal.ofReal r) (pinnedLaw ν) ≤
      ENNReal.ofReal (C * r * Real.sqrt k) := by
  have hp : MeasurePreserving (pinned 0) (ν : Measure State) (pinnedLaw ν) := by
    refine ⟨measurable_pinned 0, ?_⟩
    rw [show pinned 0 = H 0 from funext pinned_layer_zero]
    rfl
  rw [← eLpNorm_comp_measurePreserving (measurable_blockMax ..).aestronglyMeasurable hp]
  exact eLpNorm_blockMax hmax 0 j hS hr

theorem memLp_blockMax (t j : ℤ) (S : Finset ℤ) (hr : 1 ≤ r) :
    MemLp (blockMax (Shape.slope μ p) j S ∘ pinned t) (ENNReal.ofReal r) (ν : Measure State) := by
  let k := S.sup fun i => (i - j).natAbs
  have hS (i : ℤ) (hi : i ∈ S) : |i - j| ≤ (k : ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast (Finset.le_sup (f := fun x => (x - j).natAbs) hi)
  exact lt_of_le_of_lt (eLpNorm_blockMax hmax t j hS hr) ENNReal.ofReal_lt_top

theorem eLpNorm_Z (i : ℤ) (hr : 1 ≤ r) :
    eLpNorm (Z (Shape.slope μ p) i) (ENNReal.ofReal r) (ν : Measure State) ≤
      ENNReal.ofReal (C * r * Real.sqrt |(i : ℝ)|) := by
  have he : (i.natAbs : ℝ) = |(i : ℝ)| := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  rw [← he]
  refine (eLpNorm_mono_real (measurable_Z ..).aestronglyMeasurable ?_).trans
    (hmax 0 (1,-1) (Or.inr (Or.inr rfl)) r hr i.natAbs)
  intro s
  rw [Real.norm_eq_abs, Shape.slope, Z_eq_centered, abs_neg]
  have hi : |-i| ≤ (i.natAbs : ℤ) := by rw [abs_neg, Int.natCast_natAbs]
  simpa using le_centeredMax p (price μ p) 0 (1,-1) hi s

theorem memLp_Z (i : ℤ) (hr : 1 ≤ r) :
    MemLp (Z (Shape.slope μ p) i) (ENNReal.ofReal r) (ν : Measure State) :=
  lt_of_le_of_lt (eLpNorm_Z hmax i hr) ENNReal.ofReal_lt_top

end LPP.Profile
