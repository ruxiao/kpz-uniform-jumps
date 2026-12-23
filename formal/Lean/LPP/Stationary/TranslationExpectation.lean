module

public import LPP.Stationary.TranslationAffine

/-!
# Expected rewards of the translation, pp. 32–34

At depth `t` the total output change is at most `p + t + 1`, independently
of the number of columns translated. This provides a deterministic majorant
for passing from finite sums of expectations to the full translation.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set

namespace LPP.Stationary

variable {φ : ℝ → ℝ} {C : ℝ}

theorem measurable_translationTravel {Ω : Type*} [MeasurableSpace Ω]
    {W : Ω → Environment} {H : Ω → ℤ → ℝ}
    (hφ : Continuous φ) (hb : ∀ x, |φ x| ≤ C) (hw : Measurable W) (hh : Measurable H)
    (s : ℕ) (i j : ℤ) :
    Measurable (fun a => translationTravel φ C (W a) (H a) s i j) :=
  Measurable.iSup fun R => (Finset.Icc j R).measurable_sum fun r _ =>
    measurable_segmentTravel hφ hb hw hh s i j r

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : ℝ}

theorem integrable_translationTravel (hμ : ConditionB μ) (hp : (∫ x, x ∂μ) < p)
    (hφ : Continuous φ) (hm : Monotone φ) (hb : ∀ x, |φ x| ≤ C)
    (t s : ℕ) (i j : ℤ) :
    Integrable (fun ω => translationTravel φ C (translate (0, -(t : ℤ)) ω)
      (fun k => profile p (Shape.price μ p) ω (k, -(t : ℤ))) s i j) (iid μ) := by
  have hmeas := measurable_translationTravel hφ hb (iid_translate μ (0, -(t : ℤ))).measurable
    (H := fun ω k => profile p (Shape.price μ p) ω (k, -(t : ℤ)))
    (Measurable.of_eval fun _ => measurable_profile ..) s i j
  refine Integrable.of_bound hmeas.aestronglyMeasurable (2 * C * (p + t + 1)) ?_
  filter_upwards [ae_optimal hμ hp, hμ.ae_weights] with ω ho hw
  rw [Real.norm_eq_abs]
  exact abs_translationTravel_le hφ hm hb _ s i
    (fun k _ => ho.translation_bounds hw (translation_price_nonneg hμ hp) t k)

theorem tendsto_sum_integral_segmentTravel (hμ : ConditionB μ) (hp : (∫ x, x ∂μ) < p)
    (hφ : Continuous φ) (hm : Monotone φ) (hb : ∀ x, |φ x| ≤ C)
    (t s : ℕ) (i j : ℤ) :
    Tendsto (fun R => ∑ r ∈ Finset.Icc j R, ∫ ω,
        segmentTravel φ C (translate (0, -(t : ℤ)) ω)
          (fun k => profile p (Shape.price μ p) ω (k, -(t : ℤ))) s i j r ∂iid μ)
      atTop (𝓝 (∫ ω, translationTravel φ C (translate (0, -(t : ℤ)) ω)
        (fun k => profile p (Shape.price μ p) ω (k, -(t : ℤ))) s i j ∂iid μ)) := by
  let W := translate (0, -(t : ℤ))
  let H := fun ω k => profile p (Shape.price μ p) ω (k, -(t : ℤ))
  let X := fun r ω => segmentTravel φ C (W ω) (H ω) s i j r
  have hi (r : ℤ) : Integrable (X r) (iid μ) := integrable_segmentTravel hμ hp hφ hm hb t s i j r
  have he (R : ℤ) : (∑ r ∈ Finset.Icc j R, ∫ ω, X r ω ∂iid μ) =
      ∫ ω, ∑ r ∈ Finset.Icc j R, X r ω ∂iid μ :=
    (integral_finsetSum _ fun r _ => hi r).symm
  change Tendsto (fun R => ∑ r ∈ Finset.Icc j R, ∫ ω, X r ω ∂iid μ) _ _
  simp_rw [he]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 2 * C * (p + t + 1))
    (Eventually.of_forall fun R =>
      (integrable_finsetSum (Finset.Icc j R) (fun r _ => hi r)).aestronglyMeasurable)
    ?_ (integrable_const _) ?_
  · refine Eventually.of_forall fun R => ?_
    filter_upwards [ae_optimal hμ hp, hμ.ae_weights] with ω ho hw
    rw [Real.norm_eq_abs]
    exact abs_sum_segmentTravel_le hφ hm hb (W ω) s i (h := H ω) (j := j)
      (fun k _ => ho.translation_bounds hw (translation_price_nonneg hμ hp) t k) R
  · filter_upwards [ae_optimal hμ hp, hμ.ae_weights] with ω ho hw
    exact tendsto_sum_segmentTravel hφ hm hb (W ω) s i (h := H ω) (j := j)
      (fun k _ => ho.translation_bounds hw (translation_price_nonneg hμ hp) t k)

/-- At depth zero the true profile and translated environment reduce to the
affine input and the original environment. -/
theorem translationTravel_zero (φ : ℝ → ℝ) (C p q : ℝ) (ω : Environment) (s : ℕ) (i j : ℤ) :
    translationTravel φ C (translate (0, -(↑(0 : ℕ) : ℤ)) ω)
      (fun k => profile p q ω (k, -(↑(0 : ℕ) : ℤ))) s i j =
      translationTravel φ C ω (fun k => -p * k) s i j := by
  have he : translate (0, 0) ω = ω := by
    funext x
    change ω (x + 0) = ω x
    rw [add_zero]
  simp only [Nat.cast_zero, neg_zero, he, profile_boundary p q ω (x := (_, 0)) le_rfl]

theorem ae_affine_cutoff (hμ : ConditionB μ) (hp : (∫ x, x ∂μ) < p) :
    ∀ᵐ ω ∂iid μ, ∀ (s : ℕ) (k : ℤ), HasCutoff ω (fun k => -p * k) s k := by
  filter_upwards [ae_profile_cutoff hμ hp] with ω ho
  have he : translate (0, 0) ω = ω := by
    funext x
    change ω (x + 0) = ω x
    rw [add_zero]
  simpa only [he, profile_boundary p (Shape.price μ p) ω (x := (_, 0)) le_rfl] using
    ho 0 le_rfl

/-- Initial lower bound for the expected total travel. -/
theorem le_integral_translationTravel_affine (hμ : ConditionB μ) (hp : (∫ x, x ∂μ) < p)
    (hφ : Continuous φ) (hm : Monotone φ) (hb : ∀ x, |φ x| ≤ C)
    (s : ℕ) {i j : ℤ} (hji : j ≤ i) :
    (p + 1) * (C - ∫ ω, φ (profile p (Shape.price μ p) ω (j, -(s : ℤ)) -
      profile p (Shape.price μ p) ω (i, -(s : ℤ))) ∂iid μ) ≤
      ∫ ω, translationTravel φ C ω (fun k => -p * k) s i j ∂iid μ := by
  let f := fun ω => φ (profile p (Shape.price μ p) ω (j, -(s : ℤ)) -
    profile p (Shape.price μ p) ω (i, -(s : ℤ)))
  have hf : Integrable f (iid μ) := by
    refine Integrable.of_bound
      (hφ.measurable.comp ((measurable_profile ..).sub (measurable_profile ..))).aestronglyMeasurable
      C (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs]
    exact hb _
  have hi := integrable_translationTravel hμ hp hφ hm hb 0 s i j
  simp_rw [translationTravel_zero] at hi
  have hl := ((integrable_const C).sub hf).const_mul (p + 1)
  have he : (∫ ω, (p + 1) * (C - f ω) ∂iid μ) = (p + 1) * (C - ∫ ω, f ω ∂iid μ) := by
    rw [integral_const_mul, integral_sub (integrable_const _) hf, integral_const,
      probReal_univ, one_smul]
  change (p + 1) * (C - ∫ ω, f ω ∂iid μ) ≤ _
  rw [← he]
  refine integral_mono_ae hl hi ?_
  filter_upwards [ae_affine_cutoff hμ hp, ae_optimal hμ hp] with ω hc ho
  have h := le_translationTravel_affine (translation_price_nonneg hμ hp) hφ hm hb hji
    (hc s i) (hc s j)
  simpa only [ho.affine_output_eq, f, Pi.sub_apply] using h

/-- Pass any common upper bound for the finite sums to the initial test
expectation. This is the form used after the finite row iteration. -/
theorem initial_comparison_of_sum_segmentTravel_le (hμ : ConditionB μ)
    (hp : (∫ x, x ∂μ) < p) (hφ : Continuous φ) (hm : Monotone φ)
    (hb : ∀ x, |φ x| ≤ C) (s : ℕ) {i j : ℤ} (hji : j ≤ i) {A : ℝ}
    (hu : ∀ R ≥ j, (∑ r ∈ Finset.Icc j R, ∫ ω,
      segmentTravel φ C (translate (0, -(↑(0 : ℕ) : ℤ)) ω)
        (fun k => profile p (Shape.price μ p) ω (k, -(↑(0 : ℕ) : ℤ))) s i j r ∂iid μ) ≤ A) :
    (p + 1) * (C - ∫ ω, φ (profile p (Shape.price μ p) ω (j, -(s : ℤ)) -
      profile p (Shape.price μ p) ω (i, -(s : ℤ))) ∂iid μ) ≤ A := by
  have ht := tendsto_sum_integral_segmentTravel hμ hp hφ hm hb 0 s i j
  simp_rw [translationTravel_zero] at ht
  exact (le_integral_translationTravel_affine hμ hp hφ hm hb s hji).trans
    (le_of_tendsto ht ((eventually_ge_atTop j).mono fun R hR => hu R hR))

end LPP.Stationary
