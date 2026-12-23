module

public import LPP.LowerTail.OuterGeometry
public import LPP.LowerTail.OuterSteps
public import LPP.LowerTail.OuterWidth
import Mathlib.Tactic.Linarith

/-!
# Connections to the two outer rows in Proposition 3.5, p. 44

The lower piece ends immediately before entrance into the specified
vertex. The upper piece starts one row after the specified last vertex.
The choice of the outer rows works uniformly over the compact label
interval and all heights and tolerances.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace LPP.LowerTail
open Shape

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p p₀ p₁ C₀ B γ A : ℝ}
  {m r s x y : ℤ} {K : ℕ} (hμ : ConditionB μ)

include hμ

/-- Choose a common bound for all transverse slopes. -/
theorem exists_outerSlope_bound (hp₀ : (∫ t, t ∂μ) < p₀) :
    ∃ B : ℝ, 0 < B ∧ ∀ p ≥ p₀, ∀ {m : ℤ} (hm : 0 < m), |outerSlope μ p hm| ≤ B := by
  obtain ⟨D, hD, hd⟩ := scales_linear hμ hp₀
  refine ⟨D, hD, fun p hp m hm ↦ ?_⟩
  have hm' : 0 < (m : ℝ) := Int.cast_pos.mpr hm
  rw [outerSlope, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hm'.le)]
  exact (div_le_iff₀ hm').mpr (hd p hp hm).1

variable (hp : (∫ t, t ∂μ) < p) {hm : 0 < m} (hA : costScale μ p hm ≤ A)
  (hp₁ : p ≤ p₁) (hK : 0 < K) (hν : |outerSlope μ p hm| ≤ B)
  (hwide : 2 * (C₀ + (10 * shortCost + 4) + B + 1) ≤ (K : ℝ))

include hp hA hp₁ hK hν hwide

/-- The piece from row −Km up to first entrance at (x,r).
Its terminal weight is at (x,r−1). -/
theorem lower_outer_connection (hr : 0 ≤ r) (hrm : r ≤ 2 * m)
    (hx : |(x : ℝ) - outerSlope μ p hm * r - γ| ≤ C₀ * widthAt μ p hm A) :
    ∃ h : ((lowerOuterColumn γ K (outerMidpoint μ p hm A), -(K * m)) : Site) ≤ (x, r - 1),
      (∫ ω, (rowValue ω p (price μ p) h)⁻ ∂iid μ) ≤ outerLossBound μ p₁ K * A := by
  refine rowValue_loss_outer hμ hp hA hp₁ hK hr hrm (by dsimp; omega) ?_
  exact lowerOuterColumn_split (widthAt_pos hμ hp hA) hν hwide hx
    (outerShort_bound hμ hp hA hr hrm) (bandLeft μ p hm A)

/-- From the vertex just above (y,s−1) up to first entrance at row (K+2)m. -/
theorem upper_outer_connection (hs : 0 ≤ s) (hsm : s ≤ 2 * m)
    (hy : |(y : ℝ) - outerSlope μ p hm * ((s - 1 : ℤ) : ℝ) - γ| ≤ C₀ * widthAt μ p hm A) :
    ∃ h : ((y, s) : Site) ≤ (upperOuterColumn γ m (outerSlope μ p hm) K
        (outerMidpoint μ p hm A), (2 + (K : ℤ)) * m - 1),
      (∫ ω, (rowValue ω p (price μ p) h)⁻ ∂iid μ) ≤ outerLossBound μ p₁ K * A := by
  have h₁ : 0 ≤ 2 * m - s := by omega
  have h₂ : 2 * m - s ≤ 2 * m := by omega
  refine rowValue_loss_outer hμ hp hA hp₁ hK h₁ h₂ (by dsimp; rw [add_mul]; omega) ?_
  exact upperOuterColumn_split (widthAt_pos hμ hp hA) hν hwide hy
    (outerShort_bound hμ hp hA h₁ h₂) (bandLeft μ p hm A)

omit hp hA hp₁ hK hν hwide in
/-- One choice of parameters for the entire label interval. Any fixed
tube radius is allowed. Both loss bounds and the width comparison use
the same number of slabs. -/
theorem outer_connections (hp₀ : (∫ t, t ∂μ) < p₀) (hI : p₀ ≤ p₁) (C₀ : ℝ) :
    ∃ (K n : ℕ) (C : ℝ), 0 < K ∧ (2 * (K : ℤ) + 2) = 2 ^ n ∧ 0 < C ∧
    ∀ p ∈ Icc p₀ p₁, ∀ {m : ℤ} (hm : 0 < m) {A : ℝ}, costScale μ p hm ≤ A →
      let a := outerMidpoint μ p hm A
      let ν := outerSlope μ p hm
      let w := widthAt μ p hm A
      let M := (2 * (K : ℤ) + 2) * m
      let V := 4 ^ n * A
      (∀ (x r : ℤ) (γ : ℝ), 0 ≤ r → r ≤ 2 * m → |(x : ℝ) - ν * r - γ| ≤ C₀ * w →
        ∃ h : ((lowerOuterColumn γ K a, -(K * m)) : Site) ≤ (x, r - 1),
          (∫ ω, (rowValue ω p (price μ p) h)⁻ ∂iid μ) ≤ C * A) ∧
      (∀ (y s : ℤ) (γ : ℝ), 0 ≤ s → s ≤ 2 * m → |(y : ℝ) - ν * ((s - 1 : ℤ) : ℝ) - γ| ≤ C₀ * w →
        ∃ h : ((y, s) : Site) ≤ (upperOuterColumn γ m ν K a, (2 + (K : ℤ)) * m - 1),
          (∫ ω, (rowValue ω p (price μ p) h)⁻ ∂iid μ) ≤ C * A) ∧
      ∃ hM : 0 < M, costScale μ p hM ≤ V ∧ w ≤ widthAt μ p hM V ∧
        (widthAt μ p hM V : ℝ) ≤ 64000004 ^ n * w ∧
        |(firstMin μ p hM : ℝ) - M * ν| ≤ 64000004 ^ n * w := by
  obtain ⟨B, _, hb⟩ := exists_outerSlope_bound hμ hp₀
  obtain ⟨K, n, hK, hwide, he⟩ := exists_outer_slab_count C₀ (10 * shortCost + 4) B
  have hC := outerLossBound_pos hμ ((label_pos hμ hp₀).le.trans hI) K
  refine ⟨K, n, outerLossBound μ p₁ K, hK, he, hC, ?_⟩
  intro p hp m hm A hA
  have hp' := hp₀.trans_le hp.1
  have hν := hb p hp.1 hm
  have hM : 0 < (2 * (K : ℤ) + 2) * m := by positivity
  refine ⟨fun _ _ _ hr hrm hx ↦ lower_outer_connection hμ hp' hA hp.2 hK hν hwide hr hrm hx,
    fun _ _ _ hs hsm hy ↦ upper_outer_connection hμ hp' hA hp.2 hK hν hwide hs hsm hy,
    hM, ?_⟩
  exact outer_width_comparison hμ hp' hA n hM (by rw [he])

end LPP.LowerTail

