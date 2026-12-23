module

public import LPP.Profile.TwoSiteMeasure

/-! # The sum and integral formula for (4.6) -/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace LPP.Profile
open Stationary

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] (ν : ProbabilityMeasure State)
  (i j : ℤ) {T : Row → ℝ≥0∞}

/-- The marked experiment at one age and one site. -/
theorem piece_integral (hμ : ConditionB μ) (hT : Measurable T) (s : ℕ) (x : ℤ) :
    (∫⁻ t, T (result (tag s x t)) ∂piece μ ν i j s x) =
      ∫⁻ z, ENNReal.ofReal (KF μ z.1 z.2) *
        (∫⁻ σ in {σ | MarkedPair s x i j 0 z.1 z.2 σ},
          T (markedOutput s x 0 z.1 z.2 σ) ∂(ν : Measure State)) ∂noiseSquare := by
  let k : Trial → ℝ≥0∞ := fun t => ENNReal.ofReal (KF μ t.1.1 t.1.2)
  let f : Trial → ℝ≥0∞ := fun t => T (result (tag s x t))
  have hk : Measurable k := ((KF_continuous hμ).measurable.comp measurable_fst).ennreal_ofReal
  have hf : Measurable f := hT.comp (measurable_result.comp (measurable_tag s x))
  have hm := measurableSet_pairEvent s x i j
  rw [piece, lintegral_withDensity_eq_lintegral_mul _ hk hf, ← lintegral_indicator hm,
    trialLaw, lintegral_prod _ (((hk.mul hf).indicator hm).aemeasurable)]
  refine lintegral_congr fun z => ?_
  have hs : MeasurableSet {σ | MarkedPair s x i j 0 z.1 z.2 σ} :=
    hm.preimage (measurable_const.prodMk measurable_id)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator hs]
  rfl

/-- The finite sum at age s is exactly the restriction to the backward
cone. All the other sites give zero by `piece_eq_zero`. -/
theorem ageLaw_integral (hμ : ConditionB μ) (hT : Measurable T) (s : ℕ) :
    (∫⁻ r, T (result r) ∂ageLaw μ ν i j s) =
      ∑ x ∈ Finset.Icc (i-s) i, ∫⁻ z, ENNReal.ofReal (KF μ z.1 z.2) *
        (∫⁻ σ in {σ | MarkedPair s x i j 0 z.1 z.2 σ},
          T (markedOutput s x 0 z.1 z.2 σ) ∂(ν : Measure State)) ∂noiseSquare := by
  rw [ageLaw, lintegral_finsetSum_measure]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [lintegral_map (f := fun r => T (result r)) (hT.comp measurable_result) (measurable_tag s x)]
  exact piece_integral ν i j hμ hT s x

/-- Equation (4.6) on nonnegative tests with no finiteness assumption. -/
theorem Dij_eq (hμ : ConditionB μ) (hT : Measurable T) :
    Dij μ ν i j T =
      ∑' s : ℕ, ∑ x ∈ Finset.Icc (i-s) i, ∫⁻ z, ENNReal.ofReal (KF μ z.1 z.2) *
        (∫⁻ σ in {σ | MarkedPair s x i j 0 z.1 z.2 σ},
          T (markedOutput s x 0 z.1 z.2 σ) ∂(ν : Measure State)) ∂noiseSquare := by
  rw [Dij, twoSiteLaw, lintegral_sum_measure]
  exact tsum_congr (ageLaw_integral ν i j hμ hT)

end LPP.Profile
