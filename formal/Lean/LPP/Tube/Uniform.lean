module

public import LPP.Tube.CrossMean
public import LPP.Tube.CutTotal
public import LPP.Tube.Transfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Passage and transverse deviation, pp. 46–48

Uniform estimates at the slope of the least-cost endpoint. We keep the
exponential moment for the shape comparison on p. 47.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace LPP.Tube
open Shape LowerTail

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p₀ p₁ : ℝ}

theorem uniform_deviation (hμ : ConditionB μ) (hp₀ : (∫ t, t ∂μ) < p₀) (hI : p₀ ≤ p₁) :
    ∃ θ c : ℝ, 0 < θ ∧ 0 < c ∧
      ∀ p ∈ Icc p₀ p₁, ∀ {m : ℤ} (hm : 0 < m) {A : ℝ}, costScale μ p hm ≤ A →
        let w := widthAt μ p hm A
        let ν := outerSlope μ p hm
        (∀ γ z, 0 ≤ z →
          (iid μ).real (deviation m ν γ w p (price μ p) A c z) ≤
            (12 * restBound) * Real.exp (-c*z)) ∧
        (∀ γ, (∫⁻ ω, cutPeak m ν γ w w p (price μ p) (θ/A) (θ*c) ω ∂iid μ) ≤
          ENNReal.ofReal restBound * 12) := by
  obtain ⟨B,hB,hν⟩ := exists_outerSlope_bound hμ hp₀
  let R := 2 * (1+B)
  have hR : 1 ≤ R := by unfold R; linarith
  obtain ⟨D,θ,hD,hθ,ht⟩ := exists_tilt hμ hp₀ hI R
  have hd := zero_lt_one.trans (hR.trans_lt hD)
  let c := min θ ((1/4)/(θ*D))
  have hc : 0 < c := by unfold c; positivity
  have hcD : θ*c*D ≤ 1/4 := by
    have h := (le_div_iff₀ (mul_pos hθ hd)).mp (min_le_right θ ((1/4)/(θ*D)))
    unfold c
    linarith only [h]
  refine ⟨θ,c,hθ,hc,?_⟩
  intro p hp m hm A hA w ν
  have hp' := hp₀.trans_le hp.1
  have ha := (costScale_pos hμ hp' hm).trans_le hA
  have hw : 0 < w := widthAt_pos hμ hp' hA
  have hw' : 1 ≤ (w:ℝ) := by exact_mod_cast hw
  have hν' : 0 ≤ ν := div_nonneg (Nat.cast_nonneg _) (Int.cast_pos.mpr hm).le
  have hC : 2 * (1+ν) ≤ R * w := by
    have hh : ν ≤ B := (le_abs_self _).trans (hν p hp.1 hm)
    exact le_trans (by unfold R; linarith only [hh]) (le_mul_of_one_le_right
      (zero_le_one.trans hR) hw')
  have hb : |p - price μ p| ≤ splitBound μ p₀ p₁ :=
    (le_add_of_nonneg_left zero_le_one).trans (le_splitBound hμ hp₀ hp)
  obtain ⟨hξ,hcross,hrem⟩ := ht p hp hm hA
  exact ⟨deviation_tail hν' hC hR hD hb hw ha hθ hc (min_le_left ..) hcD
      restBound_pos.le hcross hrem,
    cutPeak_mean_le hν' hC hD hw (le_mul_of_one_le_left (Nat.cast_nonneg _) hR)
      hb hξ (mul_pos hθ hc).le hcD hcross hrem⟩

end LPP.Tube
