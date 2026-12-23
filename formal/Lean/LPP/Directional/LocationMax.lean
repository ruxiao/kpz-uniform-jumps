module

public import LPP.Directional.Location

/-!
# The boundary increment at a random location, pp. 49–50

Apply the common-radius estimate to the random interval joining j to I
and to the terminal point itself.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Real
open scoped ENNReal

namespace LPP.Directional

open Stationary

variable {ν : ProbabilityMeasure State} {p q P c C : ℝ} {w : ℕ}
  {m j : ℤ} {I : State → ℤ}

/-- The horizontal maximum for an interval with fixed endpoints. -/
def boundarySpanMax (p q : ℝ) (m j x : ℤ) (s : State) : ℝ :=
  ⨆ y : uIcc j x, |boundaryScore p q m j y.val s|

theorem measurable_boundarySpanMax (p q : ℝ) (m j x : ℤ) :
    Measurable (boundarySpanMax p q m j x) := by
  unfold boundarySpanMax
  refine Measurable.iSup fun y => ?_
  exact continuous_abs.measurable.comp (measurable_boundaryScore p q m j y.val)

/-- The maximum includes both endpoints, regardless of the order of j and I. -/
def boundaryIntervalMax (p q : ℝ) (m j : ℤ) (I : State → ℤ) (s : State) : ℝ :=
  boundarySpanMax p q m j (I s) s

theorem boundaryIntervalMax_nonneg (p q : ℝ) (m j : ℤ) (I : State → ℤ) (s : State) :
    0 ≤ boundaryIntervalMax p q m j I s :=
  Real.iSup_nonneg fun _ => abs_nonneg _

private theorem measurable_at_column (F : ℤ → State → ℝ)
    (hF : ∀ y, Measurable (F y)) (hI : Measurable I) :
    Measurable (fun s => F (I s) s) := by
  have he : Measurable (fun z : State × ℤ => F z.2 z.1) :=
    measurable_from_prod_countable_left hF
  exact he.comp (measurable_id.prodMk hI)

theorem measurable_boundaryIntervalMax (p q : ℝ) (m j : ℤ) (hI : Measurable I) :
    Measurable (boundaryIntervalMax p q m j I) := by
  unfold boundaryIntervalMax
  exact measurable_at_column (boundarySpanMax p q m j) (measurable_boundarySpanMax p q m j) hI

theorem le_boundaryIntervalMax (p q : ℝ) (m j : ℤ) (I : State → ℤ) (s : State)
    {y : ℤ} (hy : y ∈ uIcc j (I s)) :
    |boundaryScore p q m j y s| ≤ boundaryIntervalMax p q m j I s := by
  have : Finite (uIcc j (I s)) := (finite_uIcc _ _).to_subtype
  exact le_ciSup (Finite.bddAbove_range
    (fun y : uIcc j (I s) => |boundaryScore p q m j y.val s|)) ⟨y, hy⟩

theorem boundaryIntervalMax_le (p q : ℝ) (m j : ℤ) (I : State → ℤ) (s : State) {k : ℕ}
    (hk : |(I s : ℝ) - j| ≤ (k : ℝ)) :
    |boundaryIntervalMax p q m j I s| ≤ centeredMax p q (j,m) (1,0) k s := by
  have hi : |I s - j| ≤ (k : ℤ) := by exact_mod_cast hk
  rw [abs_of_nonneg (boundaryIntervalMax_nonneg ..)]
  refine Real.iSup_le (fun y => boundaryScore_le_centeredMax p q m j ?_ s)
    (centeredMax_nonneg ..)
  have hy := mem_uIcc.mp y.property
  rw [abs_le] at hi ⊢
  omega

section

variable (hs : ∀ z, ν.map (shift z) = ν)
  (hh : HorizontalMoments ν p (horizontalConstant P)) (hP : 0 ≤ P)
  (q : ℝ) (m j : ℤ) (hw : 0 < w) (hc : 0 < c) (hC : 0 ≤ C)
  {I : State → ℤ} (hI : Measurable I)
  (ht : ∀ z : ℝ, 1 ≤ z → (ν : Measure State).real
    {s | z < |(I s : ℝ) - j| / w} ≤ C * exp (-c * √z))

include hs hh hP hw hc hC hI ht

theorem boundaryIntervalMax_L2 :
    eLpNorm (boundaryIntervalMax p q m j I) 2 (ν : Measure State) ≤
      ENNReal.ofReal (locationConstant P c C * √(w : ℝ)) :=
  location_L2 hs hh hP q m j hw hc hC (measurable_boundaryIntervalMax p q m j hI) ht
    (ae_of_all _ fun s _ hk => boundaryIntervalMax_le p q m j I s hk)

theorem boundaryIntervalMax_mean :
    (∫ s, boundaryIntervalMax p q m j I s ∂(ν : Measure State)) ≤
      locationConstant P c C * √(w : ℝ) := by
  have h := location_mean hs hh hP q m j hw hc hC (measurable_boundaryIntervalMax p q m j hI) ht
    (ae_of_all _ fun s _ hk => boundaryIntervalMax_le p q m j I s hk)
  simpa only [abs_of_nonneg (boundaryIntervalMax_nonneg p q m j I _)] using h

theorem boundaryScore_L2 :
    eLpNorm (fun s => boundaryScore p q m j (I s) s) 2 (ν : Measure State) ≤
      ENNReal.ofReal (locationConstant P c C * √(w : ℝ)) := by
  refine location_L2 hs hh hP q m j hw hc hC (measurable_boundaryScore_comp p q m j hI) ht
    (ae_of_all _ fun s k hk => ?_)
  exact boundaryScore_le_centeredMax p q m j (by exact_mod_cast hk) s

theorem boundaryScore_mean :
    (∫ s, |boundaryScore p q m j (I s) s| ∂(ν : Measure State)) ≤
      locationConstant P c C * √(w : ℝ) :=
  integral_abs_le_of_eLpNorm_two (measurable_boundaryScore_comp p q m j hI)
    (mul_nonneg (locationConstant_nonneg ..) (sqrt_nonneg _))
    (boundaryScore_L2 hs hh hP q m j hw hc hC hI ht)

end
end LPP.Directional
