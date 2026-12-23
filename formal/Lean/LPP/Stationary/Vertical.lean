module

public import LPP.Stationary.ProfileLaw
public import LPP.Stationary.Construction
public import LPP.Shape.Duality
import Mathlib.Tactic.Linarith

/-! # Vertical control for the uniform time mixture, p. 35

The first moment needed for compactness telescopes after averaging.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal

namespace LPP.Stationary

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : ℝ}

def depthMean (μ : Measure ℝ) [IsProbabilityMeasure μ] (p : ℝ) (n : ℕ) : ℝ :=
  ∫ ω, profile p (Shape.price μ p) ω (timeSite n) ∂iid μ

@[simp] theorem depthMean_zero (μ : Measure ℝ) [IsProbabilityMeasure μ] (p : ℝ) :
    depthMean μ p 0 = 0 := by
  simp [depthMean, profile, timeSite]

theorem depthMean_le (hμ : ConditionB μ) (hp : (∫ t, t ∂μ) < p) (n : ℕ) :
    depthMean μ p n ≤ Shape.price μ p * n := by
  simpa [depthMean, timeSite] using
    expected_profile_le hμ hp (x := timeSite n) (by simp [timeSite])

theorem sample_vertical (p q : ℝ) (n : ℕ) (ω : Environment) :
    fromZero (0,1) (sample p q n ω) =
      profile p q ω (timeSite n) - profile p q ω (timeSite (n-1)) := by
  rw [fromZero, sample, shift_increment, zero_add]
  simp only [increment, height, rawState]
  cases n with
  | zero => simp [profile, timeSite]
  | succ n =>
    have he : ((0,1) : Site) + timeSite (n + 1) = timeSite n := by
      ext <;> simp [timeSite]
    rw [he, Nat.add_sub_cancel]

theorem vertical_nonneg (hμ : ConditionB μ) (hp : (∫ t, t ∂μ) < p) (n : ℕ) :
    ∀ᵐ ω ∂iid μ, 0 ≤ fromZero (0,1) (sample p (Shape.price μ p) n ω) := by
  filter_upwards [ae_optimal hμ hp, hμ.ae_weights] with ω ho hw
  rw [sample_vertical]
  cases n with
  | zero => simp
  | succ n =>
    have he : north (timeSite (n+1)) = timeSite n := by ext <;> simp [north, timeSite]
    have hs := ho.child_le (x := timeSite (n+1)) (z := north (timeSite (n+1)))
      (by simp [timeSite]; omega) (Or.inr rfl)
    rw [he] at hs
    rw [Nat.add_sub_cancel]
    linarith only [hs,(hw (timeSite (n+1))).1]

private theorem vertical_integral (hμ : ConditionB μ) (hp : (∫ t, t ∂μ) < p) (n : ℕ) :
    0 ≤ depthMean μ p n - depthMean μ p (n-1) ∧
    (∫⁻ s, ‖fromZero (0,1) s‖ₑ ∂(profileLaw μ p n : Measure State)) =
      ENNReal.ofReal (depthMean μ p n - depthMean μ p (n-1)) := by
  have ha := integrable_profile hμ hp (timeSite n)
  have hb := integrable_profile hμ hp (timeSite (n-1))
  have hn := vertical_nonneg hμ hp n
  simp only [sample_vertical] at hn
  unfold depthMean
  rw [← integral_sub ha hb]
  refine ⟨integral_nonneg_of_ae hn, ?_⟩
  have hconvert := ofReal_integral_eq_lintegral_ofReal (ha.sub hb) hn
  simp only [Pi.sub_apply] at hconvert
  rw [hconvert, profileLaw_val,
    lintegral_map (continuous_fromZero (0,1)).measurable.eNorm (measurable_sample _ _ _)]
  apply lintegral_congr_ae
  filter_upwards [hn] with ω hω
  rw [sample_vertical, Real.eNorm_of_nonneg hω]

theorem vertical_sum (hμ : ConditionB μ) (hp : (∫ t, t ∂μ) < p) (N : ℕ) :
    (∑ n ∈ Finset.range (N+1),
      ∫⁻ s, ‖fromZero (0,1) s‖ₑ ∂(profileLaw μ p n : Measure State)) =
      ENNReal.ofReal (depthMean μ p N) := by
  simp only [(vertical_integral hμ hp _).2]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => (vertical_integral hμ hp i).1)]
  congr 1
  induction N with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, Nat.add_sub_cancel]; ring

theorem average_vertical (hμ : ConditionB μ) (hp : (∫ t, t ∂μ) < p) (N : ℕ) :
    eLpNorm (fromZero (0,1)) 1 (average (profileLaw μ p) N : Measure State) ≤
      ENNReal.ofReal (Shape.price μ p) := by
  have hm : 0 ≤ ∫ t, t ∂μ := integral_nonneg_of_ae (by
    have ha : ∀ᵐ t ∂μ, t ∈ Set.Icc (0 : ℝ) 1 := by
      rw [← hμ.support]; exact Measure.support_mem_ae
    exact ha.mono fun t ht => ht.1)
  have hq := hm.trans (Shape.mean_lt_price hμ hp).le
  rw [eLpNorm_one_eq_lintegral_eNorm (continuous_fromZero _).aestronglyMeasurable,
    lintegral_average, vertical_sum hμ hp]
  have hd : depthMean μ p N ≤ ((N+1 : ℕ) : ℝ) * Shape.price μ p := by
    push_cast
    linarith only [depthMean_le hμ hp N, hq]
  refine (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hd) bot_le).trans_eq ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ← mul_assoc,
    ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]

end LPP.Stationary
