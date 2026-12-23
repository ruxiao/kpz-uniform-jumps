module

public import LPP.LowerTail.FarContinuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Endpoint scales and their minima, pp. 36–39

Proved. The linear growth of the cost beyond the cutoff makes every bounded
sublevel set finite. In particular the infimum is a minimum and has a first
minimizer. The zero-displacement path gives uniform linear upper bounds
on the minimum and on the cost scale.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace LPP.LowerTail
open Shape

variable (μ : Measure ℝ) [IsProbabilityMeasure μ] (p : ℝ) {m : ℤ}

/-- Endpoint cost `a_m(j)`, indexed by the nonnegative displacement. -/
def endpointCost (hm : 0 < m) (j : ℕ) : ℝ :=
  cost μ p (price μ p) hm (Int.natCast_nonneg j)

/-- Minimum endpoint cost `e_m`. -/
def minCost (hm : 0 < m) : ℝ := ⨅ j, endpointCost μ p hm j

/-- First minimizing displacement `j_m`. -/
def firstMin (hm : 0 < m) : ℕ :=
  sInf {j : ℕ | endpointCost μ p hm j = minCost μ p hm}

/-- The cost scale `A_m = e_m + d_m`. -/
def costScale (hm : 0 < m) : ℝ := minCost μ p hm + freeAbsMean μ p hm

/-- Sublevel interval used to define the width. -/
def costBand (hm : 0 < m) (V : ℝ) : Set ℕ := {j | endpointCost μ p hm j ≤ 2 * V}

/-- Width `w_m[V]`. -/
def widthAt (hm : 0 < m) (V : ℝ) : ℕ := (costBand μ p hm V).ncard

/-- Width at the cost scale, `w_m`. -/
def width (hm : 0 < m) : ℕ := widthAt μ p hm (costScale μ p hm)

variable {μ p} {p₀ C c V : ℝ} {j : ℕ} (hμ : ConditionB μ)

include hμ

theorem endpointCost_nonneg (hp : (∫ x, x ∂μ) < p) (hm : 0 < m) (j : ℕ) :
    0 ≤ endpointCost μ p hm j :=
  cost_nonneg hμ _ _ _ _ (price_lattice hμ hp _)

theorem endpointCost_zero_le (p : ℝ) (hm : 0 < m) :
    endpointCost μ p hm 0 ≤ price μ p * m := by
  have hi := integrable_endpoint hμ p (price μ p) hm (Int.natCast_nonneg 0)
  have h : (∫ _ : Site → ℝ, -(price μ p * m) ∂iid μ) ≤
      ∫ ω, endpointValue ω p (price μ p) hm (Int.natCast_nonneg 0) ∂iid μ := by
    refine integral_mono_ae (integrable_const _) hi ?_
    filter_upwards [hμ.ae_weights] with ω hω
    obtain ⟨i, hi, he⟩ := window_attained ω p (price μ p) hm 0
    rw [Nat.eq_zero_of_le_zero hi] at he
    exact (vertical_le_window (fun v ↦ (hω v).1) p (price μ p) hm 0).trans_eq he
  rw [integral_const, probReal_univ, one_smul] at h
  exact neg_le.mp h

theorem FarBound.mem_costBand_le (h : FarBound μ p₀ C c) (hp : p₀ ≤ p) {hm : 0 < m}
    (hj : j ∈ costBand μ p hm V) :
    (j : ℝ) ≤ max (C * m) (2 * V / (4 * c)) := by
  rcases le_total (j : ℝ) (C * m) with h₁ | h₁
  · exact h₁.trans (le_max_left _ _)
  refine le_trans ?_ (le_max_right _ _)
  rw [le_div_iff₀ (mul_pos (by norm_num) h.margin_pos)]
  have h₂ := h.cost_lower hμ hp hm (Int.natCast_nonneg j) (by simpa using h₁)
  have h₃ := h₂.trans (show endpointCost μ p hm j ≤ 2 * V from hj)
  rw [Int.cast_natCast] at h₃
  have hm' : (0 : ℝ) < m := Int.cast_pos.mpr hm
  linarith only [h₃, mul_pos h.margin_pos hm']

theorem costBand_finite (hp : (∫ x, x ∂μ) < p) (hm : 0 < m) (V : ℝ) :
    (costBand μ p hm V).Finite := by
  obtain ⟨C, c, h⟩ := exists_farBound hμ hp
  exact (finite_Iic ⌊max (C * m) (2 * V / (4 * c))⌋₊).subset
    (fun _ hj ↦ Nat.le_floor (h.mem_costBand_le hμ le_rfl hj))

theorem minCost_nonneg (hp : (∫ x, x ∂μ) < p) (hm : 0 < m) : 0 ≤ minCost μ p hm :=
  le_ciInf (endpointCost_nonneg hμ hp hm)

theorem minCost_le (hp : (∫ x, x ∂μ) < p) (hm : 0 < m) (j : ℕ) :
    minCost μ p hm ≤ endpointCost μ p hm j := by
  refine ciInf_le ⟨0, ?_⟩ j
  rintro _ ⟨i, rfl⟩
  exact endpointCost_nonneg hμ hp hm i

theorem minCost_le_vertical (hp₀ : (∫ x, x ∂μ) < p₀) (hp : p₀ ≤ p) (hm : 0 < m) :
    minCost μ p hm ≤ price μ p₀ * m :=
  (minCost_le hμ (hp₀.trans_le hp) hm 0).trans ((endpointCost_zero_le hμ p hm).trans
    (mul_le_mul_of_nonneg_right (price_antitone hμ hp₀ (hp₀.trans_le hp) hp)
      (Int.cast_nonneg hm.le)))

theorem firstMin_spec (hp : (∫ x, x ∂μ) < p) (hm : 0 < m) :
    endpointCost μ p hm (firstMin μ p hm) = minCost μ p hm := by
  let V := endpointCost μ p hm 0
  let S := costBand μ p hm V
  have hS : S.Finite := costBand_finite hμ hp hm V
  have h₀ : 0 ≤ V := endpointCost_nonneg hμ hp hm 0
  have h₁ : 0 ∈ S := show V ≤ 2 * V by linarith
  have h₂ : hS.toFinset.Nonempty := ⟨0, hS.mem_toFinset.mpr h₁⟩
  obtain ⟨i, hi, hmin⟩ := hS.toFinset.exists_min_image (endpointCost μ p hm) h₂
  have he : endpointCost μ p hm i ≤ minCost μ p hm := by
    refine le_ciInf fun j ↦ ?_
    by_cases hj : j ∈ S
    · exact hmin j (hS.mem_toFinset.mpr hj)
    · have h : 2 * V < endpointCost μ p hm j := lt_of_not_ge hj
      exact (hmin 0 (hS.mem_toFinset.mpr h₁)).trans (show V ≤ _ by linarith)
  exact Nat.sInf_mem (s := {j | endpointCost μ p hm j = minCost μ p hm})
    ⟨i, le_antisymm he (minCost_le hμ hp hm i)⟩

omit hμ in
theorem firstMin_le {hm : 0 < m} (hj : endpointCost μ p hm j = minCost μ p hm) :
    firstMin μ p hm ≤ j :=
  Nat.sInf_le (s := {i | endpointCost μ p hm i = minCost μ p hm}) hj

theorem freeAbsMean_pos (hp : (∫ x, x ∂μ) < p) (hm : 0 < m) : 0 < freeAbsMean μ p hm :=
  (free_estimates hμ hp hm).1.trans_le (free_estimates hμ hp hm).2.1

theorem minCost_le_scale (hp : (∫ x, x ∂μ) < p) (hm : 0 < m) :
    minCost μ p hm ≤ costScale μ p hm :=
  le_add_of_nonneg_right (freeAbsMean_pos hμ hp hm).le

theorem freeAbsMean_le_scale (hp : (∫ x, x ∂μ) < p) (hm : 0 < m) :
    freeAbsMean μ p hm ≤ costScale μ p hm :=
  le_add_of_nonneg_left (minCost_nonneg hμ hp hm)

/-- A uniform strictly positive lower bound in (3.7). -/
theorem costScale_lower (hp : (∫ x, x ∂μ) < p) (hm : 0 < m) :
    0 < weightSpread μ ∧ weightSpread μ ≤ costScale μ p hm :=
  ⟨weightSpread_pos hμ, (free_estimates hμ hp hm).2.1.trans (freeAbsMean_le_scale hμ hp hm)⟩

theorem costScale_pos (hp : (∫ x, x ∂μ) < p) (hm : 0 < m) : 0 < costScale μ p hm :=
  (freeAbsMean_pos hμ hp hm).trans_le (freeAbsMean_le_scale hμ hp hm)

theorem costScale_linear (hp₀ : (∫ x, x ∂μ) < p₀) (hp : p₀ ≤ p) (hm : 0 < m) :
    costScale μ p hm ≤ 3 * price μ p₀ * m := by
  unfold costScale
  linarith only [freeAbsMean_le hμ hp₀ hp hm, minCost_le_vertical hμ hp₀ hp hm]

theorem firstMin_mem (hp : (∫ x, x ∂μ) < p) {hm : 0 < m} (hV : costScale μ p hm ≤ V) :
    firstMin μ p hm ∈ costBand μ p hm V := by
  change endpointCost μ p hm _ ≤ 2 * V
  rw [firstMin_spec hμ hp]
  linarith only [hV, minCost_le_scale hμ hp hm, costScale_pos hμ hp hm]

theorem widthAt_pos (hp : (∫ x, x ∂μ) < p) {hm : 0 < m} (hV : costScale μ p hm ≤ V) :
    0 < widthAt μ p hm V :=
  (ncard_pos (costBand_finite hμ hp hm V)).mpr ⟨_, firstMin_mem hμ hp hV⟩

end LPP.LowerTail
