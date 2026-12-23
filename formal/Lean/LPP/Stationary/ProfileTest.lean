module

public import LPP.Stationary.ProfileLaw
public import LPP.Stationary.Horizontal
public import LPP.Stationary.ExponentialTest
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The comparison input for the finite-time profile, pp. 31–34

The adjusted horizontal increment plus the number of steps equals the
unadjusted height difference. Nonnegativity and integrability hold for
every finite time under (B). The comparison of integrals is the explicit
hypothesis `ProfileComparison`.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology

namespace LPP.Stationary

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p q : ℝ} {n : ℕ}

/-- The derivative inequality on p. 34 for the profile at time `n`. -/
def ProfileComparison (μ : Measure ℝ) [IsProbabilityMeasure μ] (p : ℝ) (n : ℕ) : Prop :=
  ∀ (j : ℕ) (F φ : ℝ → ℝ), (∀ x, HasDerivAt F (φ x) x) →
    Continuous φ → Monotone φ → (∃ C : ℝ, ∀ x, |φ x| ≤ C) →
      (∫ s, F (horizontalInput (j + 1) s) - F (horizontalInput j s)
        ∂(profileLaw μ p n : Measure State)) ≤
        (p + 1) * ∫ s, φ (horizontalInput (j + 1) s) ∂(profileLaw μ p n : Measure State)

theorem continuous_horizontalInput (j : ℕ) : Continuous (horizontalInput j) :=
  (continuous_fromZero _).add continuous_const

theorem horizontalInput_sample (p q : ℝ) (j n : ℕ) (ω : Environment) :
    horizontalInput j (sample p q n ω) =
      profile p q ω (timeSite n) - profile p q ω ((j : ℤ), -(n : ℤ)) + j := by
  simp only [horizontalInput, fromZero, sample, shift_increment, zero_add]
  simp [increment, height, rawState, timeSite]

private theorem label_pos (hμ : ConditionB μ) (hp : (∫ t, t ∂μ) < p) : 0 < p := by
  have hw : ∀ᵐ t ∂μ, t ∈ Set.Icc (0 : ℝ) 1 := by
    rw [← hμ.support]
    exact Measure.support_mem_ae
  exact (integral_nonneg_of_ae (hw.mono fun _ ht ↦ ht.1)).trans_lt hp

theorem horizontalInput_integrable (hμ : ConditionB μ) (hp : (∫ t, t ∂μ) < p) (n j : ℕ) :
    Integrable (horizontalInput j) (profileLaw μ p n : Measure State) := by
  have hT : MeasurePreserving (sample p (Shape.price μ p) n) (iid μ)
      (profileLaw μ p n : Measure State) := ⟨measurable_sample _ _ _, rfl⟩
  rw [← hT.integrable_comp (continuous_horizontalInput j).aestronglyMeasurable]
  have hi := ((integrable_profile hμ hp (timeSite n)).sub
    (integrable_profile hμ hp ((j : ℤ), -(n : ℤ)))).add (integrable_const (j : ℝ))
  exact hi.congr (Eventually.of_forall fun ω ↦ (horizontalInput_sample _ _ _ _ ω).symm)

private theorem Optimal.horizontal_le {ω : Environment} (ho : Optimal p q ω)
    (hw : ∀ y, ω y ∈ Set.Icc (0 : ℝ) 1) (hp : 0 < p) (n j : ℕ) :
    profile p q ω ((j : ℤ), -(n : ℤ)) ≤ profile p q ω (timeSite n) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [profile, timeSite]
    exact mul_nonneg hp.le (Nat.cast_nonneg _)
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    have hx : (((j : ℤ), -(n : ℤ)) : Site).2 < 0 := neg_neg_of_pos (by exact_mod_cast hn)
    have he := ho.child_le hx (Or.inl rfl)
    have hb := (le_add_of_nonneg_left (hw _).1).trans he
    simpa only [east, Nat.cast_succ] using hb.trans ih

theorem horizontalInput_nonneg (hμ : ConditionB μ) (hp : (∫ t, t ∂μ) < p) (n j : ℕ) :
    ∀ᵐ s ∂(profileLaw μ p n : Measure State), 0 ≤ horizontalInput j s := by
  rw [profileLaw_val, ae_map_iff (measurable_sample _ _ _).aemeasurable
    (measurableSet_le measurable_const (continuous_horizontalInput j).measurable)]
  filter_upwards [ae_optimal hμ hp, hμ.ae_weights] with ω ho hw
  rw [horizontalInput_sample]
  exact add_nonneg (sub_nonneg.mpr (ho.horizontal_le hw (label_pos hμ hp) n j))
    (Nat.cast_nonneg _)

/-- All parts of the increment test except the displayed comparison follow
from the actual profile law. -/
theorem profile_increment_test (hμ : ConditionB μ) (hp : (∫ t, t ∂μ) < p)
    (hn : ProfileComparison μ p n) :
    IncrementTest (profileLaw μ p n : Measure State) horizontalInput (p + 1) where
  positive := add_pos (label_pos hμ hp) one_pos
  zero := Eventually.of_forall fun s ↦ by
    simp [horizontalInput, fromZero, increment]
    exact sub_self _
  nonneg := horizontalInput_nonneg hμ hp n
  integrable := horizontalInput_integrable hμ hp n
  test := hn

/-- At time zero the increments are deterministic. The mean value theorem
and monotonicity of the derivative give the comparison. -/
theorem profileComparison_zero (hμ : ConditionB μ) (hp : (∫ t, t ∂μ) < p) :
    ProfileComparison μ p 0 := by
  intro j F φ hd _ hmono _
  let a := (j : ℝ) * (p + 1)
  let b := ((j + 1 : ℕ) : ℝ) * (p + 1)
  have hab : b - a = p + 1 := by simp [a, b, add_mul]
  have hp' : 0 < p + 1 := add_pos (label_pos hμ hp) one_pos
  have hlt : a < b := sub_pos.mp (hab.symm ▸ hp')
  have hc : Continuous F := continuous_iff_continuousAt.mpr fun x ↦ (hd x).continuousAt
  obtain ⟨c, hcm, hφ⟩ := exists_hasDerivAt_eq_slope F φ hlt hc.continuousOn (fun x _ ↦ hd x)
  have he (k : ℕ) : ∀ᵐ s ∂(profileLaw μ p 0 : Measure State),
      horizontalInput k s = (k : ℝ) * (p + 1) := by
    rw [profileLaw_val, ae_map_iff (measurable_sample _ _ _).aemeasurable
      (isClosed_eq (continuous_horizontalInput k) continuous_const).measurableSet]
    refine Eventually.of_forall fun ω ↦ ?_
    rw [horizontalInput_sample]
    simp [profile, timeSite]
    ring
  have h₁ : (fun s ↦ F (horizontalInput (j + 1) s) - F (horizontalInput j s))
      =ᵐ[(profileLaw μ p 0 : Measure State)] fun _ ↦ F b - F a := by
    filter_upwards [he j, he (j + 1)] with s ha hb
    rw [ha, hb]
  have h₂ : (fun s ↦ φ (horizontalInput (j + 1) s))
      =ᵐ[(profileLaw μ p 0 : Measure State)] fun _ ↦ φ b :=
    (he (j + 1)).mono fun _ h ↦ congrArg φ h
  rw [integral_congr_ae h₁, integral_congr_ae h₂, integral_const, integral_const,
    probReal_univ, one_smul, one_smul, mul_comm, ← div_le_iff₀ hp', ← hab, ← hφ]
  exact hmono hcm.2.le

end LPP.Stationary

