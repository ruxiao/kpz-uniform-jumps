module

public import LPP.Tube.Split

/-!
# The splitting constant on a price interval, p. 45

Since the vertical price is nonincreasing, the maximum of the absolute
difference of prices is attained at one of the endpoints.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace LPP.Tube

open Shape

/-- The uniform additive constant in the squaring inequality. -/
def splitBound (μ : Measure ℝ) [IsProbabilityMeasure μ] (p₀ p₁ : ℝ) : ℝ :=
  1 + max |p₀ - price μ p₀| |p₁ - price μ p₁|

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p₀ p₁ p z : ℝ}

theorem splitBound_pos (μ : Measure ℝ) [IsProbabilityMeasure μ] (p₀ p₁ : ℝ) :
    0 < splitBound μ p₀ p₁ :=
  add_pos_of_pos_of_nonneg one_pos ((abs_nonneg _).trans (le_max_left ..))

theorem le_splitBound (hμ : ConditionB μ) (hp₀ : (∫ t, t ∂μ) < p₀) (hp : p ∈ Icc p₀ p₁) :
    1 + |p - price μ p| ≤ splitBound μ p₀ p₁ := by
  have hl := hp₀.trans_le hp.1
  have h₀ := price_antitone hμ hp₀ hl hp.1
  have h₁ := price_antitone hμ hl (hl.trans_le hp.2) hp.2
  apply add_le_add_right
  apply abs_le.mpr
  exact ⟨(neg_le_neg (le_max_left ..)).trans
    ((neg_abs_le _).trans (sub_le_sub hp.1 h₀)),
    (sub_le_sub hp.2 h₁).trans ((le_abs_self _).trans (le_max_right ..))⟩

theorem splitBound_eq (hμ : ConditionB μ) (hp₀ : (∫ t, t ∂μ) < p₀) (hI : p₀ ≤ p₁) :
    splitBound μ p₀ p₁ = 1 + sSup ((fun p => |p - price μ p|) '' Icc p₀ p₁) := by
  have hmax : IsGreatest ((fun p => |p - price μ p|) '' Icc p₀ p₁)
      (max |p₀ - price μ p₀| |p₁ - price μ p₁|) := by
    constructor
    · rcases le_total |p₀ - price μ p₀| |p₁ - price μ p₁| with h | h
      · exact ⟨p₁, right_mem_Icc.mpr hI, (max_eq_right h).symm⟩
      · exact ⟨p₀, left_mem_Icc.mpr hI, (max_eq_left h).symm⟩
    · rintro _ ⟨p, hp, rfl⟩
      exact le_of_add_le_add_left (le_splitBound hμ hp₀ hp)
  rw [hmax.csSup_eq]
  rfl

theorem above_interval_recurrence (hμ : ConditionB μ) (S : Set Site)
    (hp₀ : (∫ t, t ∂μ) < p₀) (hp : p ∈ Icc p₀ p₁) (hz : 0 ≤ z) :
    (iid μ).real (above (pieces S) p (price μ p) (2*z + splitBound μ p₀ p₁)) ≤
      ((iid μ).real (above (pieces S) p (price μ p) z)) ^ 2 :=
  above_pieces_recurrence hμ S (hp₀.trans_le hp.1) hz (le_splitBound hμ hp₀ hp)

end LPP.Tube
