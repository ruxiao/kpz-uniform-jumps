module

public import LPP.Tube.Length
public import LPP.LowerTail.ScalesWidth
import Mathlib.Tactic.Linarith

/-!
# Comparison of the discrete width and the shape length (3.15), pp. 47–48

The upper bound on width uses (3.4) and the length of a convex sublevel.
The reverse bound and the displacement at a contact are consequences of the
pointwise estimate (3.16), taken explicitly as a hypothesis here.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace LPP.Tube
open LowerTail Shape

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p₀ p₁ p A C ρ : ℝ} {m : ℤ} {hm : 0 < m}

/-- A displacement counted in the width lies in the doubled sublevel
after division by the height. -/
theorem costBand_mem_sublevel (hμ : ConditionB μ) (hp : (∫ x, x ∂μ) < p)
    {i : ℕ} (hi : i ∈ costBand μ p hm A) :
    (i : ℝ) / m ∈ deficitSublevel μ p (2 * (A / m)) := by
  have hm' : 0 < (m : ℝ) := Int.cast_pos.mpr hm
  have h := (cost_deficit hμ hp hm (Int.natCast_nonneg i)).2.trans hi
  rw [Int.cast_natCast] at h
  refine ⟨div_nonneg (Nat.cast_nonneg _) hm'.le, ?_⟩
  rw [← mul_div_assoc, le_div_iff₀' hm']
  exact h

/-- Integer counting in the doubled sublevel, before absorbing one lattice point. -/
theorem widthAt_le_one_add_length (hμ : ConditionB μ) (hp : (∫ x, x ∂μ) < p)
    (hA : costScale μ p hm ≤ A) :
    (widthAt μ p hm A : ℝ) ≤ 1 + 2 * (m : ℝ) * sublevelLength μ p (A / m) := by
  have hm' : 0 < (m : ℝ) := Int.cast_pos.mpr hm
  have hs := div_nonneg ((costScale_pos hμ hp hm).trans_le hA).le hm'.le
  obtain ⟨a, b, hab, he, hw⟩ := costBand_interval hμ hp hA
  have ha := costBand_mem_sublevel hμ hp (he.symm ▸ left_mem_Icc.mpr hab)
  have hb := costBand_mem_sublevel hμ hp (he.symm ▸ right_mem_Icc.mpr hab)
  have hd := (sub_le_sublevelLength hμ hp ha hb).trans (sublevelLength_double hμ hp hs)
  have hl := mul_le_mul_of_nonneg_left hd hm'.le
  rw [mul_sub, mul_div_cancel₀ _ hm'.ne', mul_div_cancel₀ _ hm'.ne'] at hl
  have hc : (widthAt μ p hm A : ℝ) + a = b + (1 : ℝ) := by
    exact_mod_cast (show widthAt μ p hm A + a = b + 1 by omega)
  linarith only [hc, hl]

theorem scaled_length_lower (hμ : ConditionB μ) (hp : (∫ x, x ∂μ) < p)
    (hm : 0 < m) (ha : 0 ≤ A) : A / p ≤ (m : ℝ) * sublevelLength μ p (A / m) := by
  have hm' : 0 < (m : ℝ) := Int.cast_pos.mpr hm
  have h := mul_le_mul_of_nonneg_left (sublevelLength_lower hμ hp
    (div_nonneg ha hm'.le)) hm'.le
  rwa [← mul_div_assoc, mul_div_cancel₀ _ hm'.ne'] at h

/-- The width upper bound in (3.15), uniform in all labels at most `p₁`
and strictly above the mean. -/
theorem widthAt_le_length (hμ : ConditionB μ) (hp : (∫ x, x ∂μ) < p) (hp₁ : p ≤ p₁)
    (hA : costScale μ p hm ≤ A) :
    (widthAt μ p hm A : ℝ) ≤ (2 + p₁ / weightSpread μ) *
      ((m : ℝ) * sublevelLength μ p (A / m)) := by
  have hp' := label_pos hμ hp
  obtain ⟨hδ, hδ'⟩ := costScale_lower hμ hp hm
  have hδA := hδ'.trans hA
  have ha := (hδ.trans_le hδA).le
  have hl := scaled_length_lower hμ hp hm ha
  have hpos := (div_nonneg ha hp'.le).trans hl
  have h₁ : 1 ≤ p₁ / weightSpread μ * ((m : ℝ) * sublevelLength μ p (A / m)) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hδ, one_mul]
    exact hδA.trans (((div_le_iff₀' hp').mp hl).trans (mul_le_mul_of_nonneg_right hp₁ hpos))
  linarith only [widthAt_le_one_add_length hμ hp hA, h₁]

/-- Evaluate (3.16) at a contact. -/
theorem firstMin_sub_contact_le
    (hbound : ∀ x : ℝ, 0 ≤ x →
      |(m : ℝ) * x - firstMin μ p hm| ≤
        C * widthAt μ p hm A * (1 + m * deficit μ p x / A))
    (hρ : ρ ∈ contacts μ p) :
    |(firstMin μ p hm : ℝ) - m * ρ| ≤ C * widthAt μ p hm A := by
  rw [abs_sub_comm]
  simpa only [hρ.2, mul_zero, zero_div, add_zero, mul_one] using hbound ρ hρ.1

/-- Evaluate (3.16) at the two endpoints of the shape sublevel interval. -/
theorem length_le_widthAt (hμ : ConditionB μ) (hp : (∫ x, x ∂μ) < p)
    (hA : costScale μ p hm ≤ A) (hC : 0 ≤ C)
    (hbound : ∀ x : ℝ, 0 ≤ x →
      |(m : ℝ) * x - firstMin μ p hm| ≤
        C * widthAt μ p hm A * (1 + m * deficit μ p x / A)) :
    (m : ℝ) * sublevelLength μ p (A / m) ≤ 4 * C * widthAt μ p hm A := by
  have hm' : 0 < (m : ℝ) := Int.cast_pos.mpr hm
  have ha := (costScale_pos hμ hp hm).trans_le hA
  have hpoint (x : ℝ) (hx : x ∈ deficitSublevel μ p (A / m)) :
      |(m : ℝ) * x - firstMin μ p hm| ≤ C * widthAt μ p hm A * 2 := by
    refine (hbound x hx.1).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have hd : (m : ℝ) * deficit μ p x / A ≤ 1 :=
      (div_le_one ha).mpr ((le_div_iff₀' hm').mp hx.2)
    linarith only [hd]
  obtain ⟨a, b, hab, he, hl⟩ := deficitSublevel_interval hμ hp (div_nonneg ha.le hm'.le)
  have h₁ := (abs_le.mp (hpoint a (he.symm ▸ left_mem_Icc.mpr hab))).1
  have h₂ := (abs_le.mp (hpoint b (he.symm ▸ right_mem_Icc.mpr hab))).2
  rw [hl]
  linarith only [h₁, h₂]

/-- The three conclusions of (3.15) from the uniform bound (3.16). -/
theorem length_comparison_of_bound (hμ : ConditionB μ) (hp₀ : (∫ x, x ∂μ) < p₀)
    (hI : p₀ ≤ p₁) (hC : 0 < C)
    (hbound : ∀ p ∈ Icc p₀ p₁, ∀ {m : ℤ} (hm : 0 < m) {A : ℝ}, costScale μ p hm ≤ A →
      ∀ x : ℝ, 0 ≤ x →
        |(m : ℝ) * x - firstMin μ p hm| ≤
          C * widthAt μ p hm A * (1 + m * deficit μ p x / A)) :
    ∃ B : ℝ, 0 < B ∧ ∀ p ∈ Icc p₀ p₁, ∀ {m : ℤ} (hm : 0 < m) {A : ℝ},
      costScale μ p hm ≤ A →
      (widthAt μ p hm A : ℝ) ≤ B * ((m : ℝ) * sublevelLength μ p (A / m)) ∧
      (m : ℝ) * sublevelLength μ p (A / m) ≤ B * widthAt μ p hm A ∧
      ∀ ρ ∈ contacts μ p, |(firstMin μ p hm : ℝ) - m * ρ| ≤ B * widthAt μ p hm A := by
  let L := 2 + p₁ / weightSpread μ
  have hp₁ := (label_pos hμ hp₀).trans_le hI
  have hδ := weightSpread_pos hμ
  have hL : 0 < L := by unfold L; positivity
  refine ⟨max L (4 * C), hL.trans_le (le_max_left _ _), ?_⟩
  intro p hp m hm A hA
  have hp' := hp₀.trans_le hp.1
  have hb := hbound p hp hm hA
  have hn : 0 ≤ (m : ℝ) * sublevelLength μ p (A / m) :=
    mul_nonneg (Int.cast_pos.mpr hm).le measureReal_nonneg
  have hw := Nat.cast_nonneg (α := ℝ) (widthAt μ p hm A)
  refine ⟨(widthAt_le_length hμ hp' hp.2 hA).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hn),
    (length_le_widthAt hμ hp' hA hC.le hb).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hw), ?_⟩
  exact fun _ hρ => (firstMin_sub_contact_le hb hρ).trans
    (mul_le_mul_of_nonneg_right ((show C ≤ 4 * C by linarith).trans (le_max_right _ _)) hw)

end LPP.Tube
