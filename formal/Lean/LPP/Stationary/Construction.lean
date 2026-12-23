module

public import LPP.Stationary.Tightness

/-!
# From time translates to Lemma 3.1, pp. 31 and 35–36

Conditional on the construction of the finite-time laws with the correct
marginal, translations, local updates and two averaged moment estimates.
The limit includes the original constants in (3.2), all mean increments,
and a single event for all recovering paths and all their limit directions.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal

namespace LPP.Stationary

variable {π : ProbabilityMeasure Environment} {τ : ℕ → ProbabilityMeasure State}
  {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : ℝ} {C : ℝ → ℝ}

theorem HorizontalMoments.average (hh : ∀ n, HorizontalMoments (τ n) p C) (N : ℕ) :
    HorizontalMoments (average τ N) p C := by
  intro r hr k hk
  exact average_moment τ (zero_lt_one.trans_le hr)
    ((continuous_increment _ _).sub continuous_const) (fun n ↦ hh n _ hr k hk) N

theorem HorizontalMoments.limit {ν : ProbabilityMeasure State}
    (hlim : Tendsto τ atTop (𝓝 ν))
    (hh : ∀ n, HorizontalMoments (τ n) p C) : HorizontalMoments ν p C := by
  intro r hr k hk
  exact moment_bound_of_tendsto hlim (zero_lt_one.trans_le hr)
    ((continuous_increment _ _).sub continuous_const) (fun n ↦ hh n _ hr k hk)

/-- The actual weak limit of a subsequence of the uniform mixtures, including
the vertical first moment bound and all finite exponents of (3.2). -/
theorem TimeTranslates.limit_moments (h : TimeTranslates τ π) (hμ : ConditionB μ)
    (hm : (π : Measure Environment) = iid μ)
    (hh : ∀ n, HorizontalMoments (average τ n) p C)
    {D : ℝ} (hv : ∀ n, eLpNorm (fromZero (0, 1)) 1 (average τ n : Measure State) ≤
      ENNReal.ofReal D) :
    ∃ (ν : ProbabilityMeasure State) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun n ↦ average τ (φ n)) atTop (𝓝 ν) ∧ RecoveringLaw π ν ∧
      HorizontalMoments ν p C ∧
      eLpNorm (fromZero (0, 1)) 1 (ν : Measure State) ≤ ENNReal.ofReal D := by
  have hrow (x : Site) :
      Tendsto (fun n ↦ (average τ n : Measure State) {s | ¬Update x s}) atTop (𝓝 0) :=
    average_rare τ ((h.localRule x).mono fun _ hx ↦ ae_iff.mp hx)
  obtain ⟨ν, φ, hφ, ht, hr⟩ := exists_recovering_limit (average τ) π
    (h.tight hμ hm hh hv) h.average_marginal
    (fun z ↦ ⟨_, ratio_tendsto_zero z.2.natAbs, h.average_shift z⟩) hrow
  refine ⟨ν, φ, hφ, ht, hr, HorizontalMoments.limit ht (fun i ↦ hh (φ i)), ?_⟩
  simpa only [ENNReal.ofReal_one] using moment_bound_of_tendsto ht one_pos
    (continuous_fromZero (0, 1)) (B := ENNReal.ofReal D)
    (fun n ↦ by simpa only [ENNReal.ofReal_one] using hv (φ n))

/-- The stationary field of Lemma 3.1 with the conclusion about every
recovering path, conditional only on the finite-time inputs. -/
theorem TimeTranslates.exists_limit (h : TimeTranslates τ π) (hμ : ConditionB μ)
    (hm : (π : Measure Environment) = iid μ) (hp : (∫ x, x ∂μ) < p)
    (hh : ∀ n, HorizontalMoments (average τ n) p C)
    {D : ℝ} (hv : ∀ n, eLpNorm (fromZero (0, 1)) 1 (average τ n : Measure State) ≤
      ENNReal.ofReal D) :
    ∃ ν : ProbabilityMeasure State, RecoveringLaw π ν ∧ HorizontalMoments ν p C ∧
      (∀ v, Integrable (fromZero v) (ν : Measure State)) ∧
      (∀ x y : Site, (∫ s, increment s x y ∂(ν : Measure State)) =
        p * (y - x).1 + Shape.price μ p * (y - x).2) ∧
      (∀ᵐ s ∂(ν : Measure State), ∀ γ, RecoveringPath s γ → ∀ z,
        AccumulationDirection γ z → 0 < z.2 ∧
          ∃ ρ ∈ Shape.contacts μ p, z = z.2 • (ρ, (1 : ℝ))) := by
  obtain ⟨ν, _, _, _, hr, hb, hd⟩ := h.limit_moments hμ hm hh hv
  have hi : Integrable (fromZero (0, 1)) (ν : Measure State) :=
    memLp_one_iff_integrable.mp (hd.trans_lt ENNReal.ofReal_lt_top)
  exact ⟨ν, hr, hb, hr.integrable_fromZero hb.integrable hi, hr.conclusions hμ hm hp hb hi⟩

end LPP.Stationary

