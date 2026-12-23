module

public import LPP.Stationary.OneRow
public import LPP.Stationary.IterationComparison
public import LPP.Stationary.VerticalTail
public import LPP.Stationary.Reduction
public import LPP.LowerTail.ScaleStationary

/-!
# Stationary increments, Lemma 3.1 and inequality (3.9)

Only the model assumption (B) and the specified label are needed.
The proof on pp. 32–34 uses a level-by-level comparison with two
exchanged weights. See Curves, RowBalance and OneRow. In particular,
the test-function comparison is proved here for the actual product law.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace LPP.Stationary

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : ℝ}

theorem profileComparison (hμ : ConditionB μ) (hp : (∫ t, t ∂μ) < p) (n : ℕ) :
    ProfileComparison μ p n := by
  rcases n.eq_zero_or_pos with rfl | hn
  · exact profileComparison_zero hμ hp
  · exact profileComparison_of_row hμ hp (Coupling.one_row hμ hp) n hn

theorem horizontal_profile (hμ : ConditionB μ) (hp : (∫ t, t ∂μ) < p) (n : ℕ) :
    HorizontalMoments (profileLaw μ p n) p (horizontalConstant (p+1)) :=
  (profile_increment_test hμ hp (profileComparison hμ hp n)).horizontal

theorem vertical_tail_interval {p₀ p₁ : ℝ} (hμ : ConditionB μ)
    (hp₀ : (∫ t, t ∂μ) < p₀) (hI : p₀ ≤ p₁) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ p ∈ Set.Icc p₀ p₁, ∀ (n : ℕ) (z : ℝ), 0 ≤ z →
        (profileLaw μ p n : Measure State).real {s | z < fromZero (0,1) s} ≤
          C * Real.exp (-c * z) := by
  obtain ⟨c,C,hc,hC,h⟩ := profile_vertical_tail_interval hμ hp₀ hI
  exact ⟨c,C,hc,hC,fun p hp =>
    h p hp (fun n _ => profileComparison hμ (hp₀.trans_le hp.1) n)⟩

/-- Lemma 3.1 in the notation used by the subsequent scale estimates. -/
theorem stationary_increments (hμ : ConditionB μ) (hp : (∫ t, t ∂μ) < p) :
    ∃ ν : ProbabilityMeasure State, RecoveringLaw (iidLaw μ) ν ∧
      HorizontalMoments ν p (horizontalConstant (p+1)) ∧
      (∀ v, Integrable (fromZero v) (ν : Measure State)) ∧
      (∀ x y : Site, (∫ s, increment s x y ∂(ν : Measure State)) =
        p * (y - x).1 + Shape.price μ p * (y - x).2) ∧
      (∀ᵐ s ∂(ν : Measure State), ∀ γ, RecoveringPath s γ → ∀ z,
        AccumulationDirection γ z → 0 < z.2 ∧
          ∃ ρ ∈ Shape.contacts μ p, z = z.2 • (ρ, (1 : ℝ))) :=
  stationary_of_comparison hμ hp (fun n _ => profileComparison hμ hp n)

/-- Explicit simultaneous realization, including the zero-length case of
(3.2) and the expectation estimate (3.9) on the same probability space.
The constant in (3.2) can be taken at any common upper label. -/
theorem lemma_3_1 (hμ : ConditionB μ) (hp : (∫ t, t ∂μ) < p)
    {p₁ : ℝ} (hmax : p ≤ p₁) :
    ∃ ν : ProbabilityMeasure State,
      ν.map weights = iidLaw μ ∧ (∀ z, ν.map (shift z) = ν) ∧
      (∀ᵐ s ∂(ν : Measure State),
        (∀ x y z, increment s x y + increment s y z = increment s x z) ∧
        (∀ x, min (increment s x (east x)) (increment s x (north x)) = weights s x) ∧
        ∀ γ, RecoveringPath s γ → ∀ z, AccumulationDirection γ z →
          0 < z.2 ∧ ∃ ρ ∈ Shape.contacts μ p, z = z.2 • (ρ, (1 : ℝ))) ∧
      (∀ v, Integrable (fromZero v) (ν : Measure State)) ∧
      (∀ x y : Site, (∫ s, increment s x y ∂(ν : Measure State)) =
        p * (y - x).1 + Shape.price μ p * (y - x).2) ∧
      (∀ r : ℝ, 1 ≤ r → ∀ n : ℕ,
        eLpNorm (fun s => increment s 0 (n • (1, 0)) - n * p) (ENNReal.ofReal r)
          (ν : Measure State) ≤ ENNReal.ofReal (horizontalConstant (p₁+1) r * Real.sqrt n)) ∧
      (∀ {m : ℤ} (hm : 0 < m) {k : ℕ}, k < LowerTail.width μ p hm →
        (∫ s, |increment s 0 (k,0) - p * k| ∂(ν : Measure State)) ≤
          12 * LowerTail.costScale μ p hm) := by
  obtain ⟨ν,hl,hh,hi,he,hd⟩ := stationary_increments hμ hp
  refine ⟨ν,hl.marginal,hl.stationary,?_,hi,he,?_,fun {_} _ {_} hk =>
    LowerTail.stationary_width_bound hμ hp hl hi he hk⟩
  · filter_upwards [hl.localRule,hd] with s hlocal hdir
    exact ⟨increment_add s, fun x => recovery (hlocal x), hdir⟩
  · intro r hr n
    have hr0 : 0 ≤ r := zero_le_one.trans hr
    refine (hh.bound hr n).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg n)))
    unfold horizontalConstant
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add hmax le_rfl) (by positivity)) (by positivity)

end LPP.Stationary
