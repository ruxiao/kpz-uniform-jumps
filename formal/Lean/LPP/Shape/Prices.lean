module

public import LPP.Shape.Extension

/-! # Two sections of the shape and the vertical supporting price, pp. 2, 30 -/

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace LPP.Shape

variable (μ : Measure ℝ) [IsProbabilityMeasure μ]

def simplex (v : ℝ) := realShape μ (v, 1 - v)

def crossSection (x : ℝ) := realShape μ (x, 1)

def price (p : ℝ) := sSup ((fun x => crossSection μ x - p * x) '' Ici 0)

def deficit (p x : ℝ) := p * x + price μ p - crossSection μ x

def contacts (p : ℝ) := {x | 0 ≤ x ∧ deficit μ p x = 0}

variable {μ}

theorem crossSection_concave (hμ : ConditionB μ) :
    ConcaveOn ℝ (Ici 0) (crossSection μ) := by
  refine ⟨convex_Ici _, fun x hx y hy a b ha hb hab => ?_⟩
  have h := (realShape_concave hμ).2
    (show (x, (1 : ℝ)) ∈ Ici (0 : ℝ × ℝ) from ⟨hx, zero_le_one⟩)
    (show (y, (1 : ℝ)) ∈ Ici (0 : ℝ × ℝ) from ⟨hy, zero_le_one⟩) ha hb hab
  simpa [crossSection, Prod.smul_mk, Prod.mk_add_mk, hab] using h

theorem simplex_concave (hμ : ConditionB μ) : ConcaveOn ℝ (Icc 0 1) (simplex μ) := by
  refine ⟨convex_Icc _ _, fun x hx y hy a b ha hb hab => ?_⟩
  have h := (realShape_concave hμ).2
    (show (x, 1 - x) ∈ Ici (0 : ℝ × ℝ) from ⟨hx.1, sub_nonneg.mpr hx.2⟩)
    (show (y, 1 - y) ∈ Ici (0 : ℝ × ℝ) from ⟨hy.1, sub_nonneg.mpr hy.2⟩) ha hb hab
  have he : a * (1 - x) + b * (1 - y) = 1 - (a * x + b * y) := by
    rw [mul_sub, mul_sub, mul_one, mul_one, sub_add_sub_comm, hab]
  simpa [simplex, Prod.smul_mk, Prod.mk_add_mk, he] using h

end LPP.Shape
