module

public import LPP.Stationary.Moments

/-!
# Uniform choice of the time origin, p. 35

Averaging the laws of the first N + 1 time translates gives the law after
an independent uniform choice of time. The boundary error of a fixed
translation is at most the absolute vertical displacement divided by N + 1.
The same averaging preserves all the moment estimates.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal

namespace LPP.Stationary

variable (τ : ℕ → ProbabilityMeasure State)

private theorem cancel_count (N : ℕ) (b : ℝ≥0∞) :
    ((N + 1 : ℕ) : ℝ≥0∞)⁻¹ * (∑ _i ∈ Finset.range (N + 1), b) = b := by
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
    ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]

/-- The mixture with one equally likely term for each of the N + 1 origins. -/
def average (N : ℕ) : ProbabilityMeasure State :=
  ⟨((N + 1 : ℕ) : ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.range (N + 1), (τ i : Measure State), by
    constructor
    rw [smul_apply, sum_apply, smul_eq_mul]
    simp only [measure_univ]
    exact cancel_count _ _⟩

theorem average_val (N : ℕ) : (average τ N : Measure State) =
    ((N + 1 : ℕ) : ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.range (N + 1), (τ i : Measure State) := rfl

theorem average_apply (N : ℕ) (A : Set State) :
    (average τ N : Measure State) A =
      ((N + 1 : ℕ) : ℝ≥0∞)⁻¹ * ∑ i ∈ Finset.range (N + 1), (τ i : Measure State) A := by
  simp only [average_val, smul_apply, sum_apply, smul_eq_mul]

theorem average_le {A : Set State} {b : ℝ≥0∞}
    (h : ∀ i, (τ i : Measure State) A ≤ b) (N : ℕ) : (average τ N : Measure State) A ≤ b := by
  rw [average_apply]
  exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ h i) bot_le).trans_eq
    (cancel_count _ _)

theorem lintegral_average (N : ℕ) (f : State → ℝ≥0∞) :
    (∫⁻ s, f s ∂(average τ N : Measure State)) =
      ((N + 1 : ℕ) : ℝ≥0∞)⁻¹ *
        ∑ i ∈ Finset.range (N + 1), ∫⁻ s, f s ∂(τ i : Measure State) := by
  simp only [average_val, lintegral_smul_measure, smul_eq_mul, lintegral_finsetSum_measure]

theorem average_moment {r : ℝ} (hr : 0 < r) {f : State → ℝ} (hf : Continuous f)
    {B : ℝ≥0∞} (hb : ∀ n, eLpNorm f (ENNReal.ofReal r) (τ n : Measure State) ≤ B)
    (N : ℕ) :
    eLpNorm f (ENNReal.ofReal r) (average τ N : Measure State) ≤ B := by
  rw [moment_bound_iff hr hf, lintegral_average]
  exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
    (moment_bound_iff hr hf _ _).mp (hb i)) bot_le).trans_eq (cancel_count _ _)

theorem average_first {f : State → ℝ} (hf : Continuous f) {B : ℝ≥0∞}
    (hb : ∀ n, eLpNorm f 1 (τ n : Measure State) ≤ B) (N : ℕ) :
    eLpNorm f 1 (average τ N : Measure State) ≤ B := by
  simpa only [ENNReal.ofReal_one] using average_moment τ one_pos hf
    (B := B) (by simpa only [ENNReal.ofReal_one]) N

theorem ratio_tendsto_zero (B : ℝ) :
    Tendsto (fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ≥0∞)⁻¹ * ENNReal.ofReal B) atTop (𝓝 0) := by
  have ht : Tendsto (fun N : ℕ ↦ B / ((N + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp
      (tendsto_add_atTop_nat 1))
  have he := ENNReal.tendsto_ofReal ht
  rw [ENNReal.ofReal_zero] at he
  refine he.congr fun N ↦ ?_
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast, ENNReal.div_eq_inv_mul]

private theorem prefix_bound {f : ℕ → ℝ≥0∞} (hf : ∀ i, f i ≤ 1) (N r : ℕ) :
    (∑ i ∈ Finset.range N, f i) ≤ r + ∑ i ∈ Finset.range N, f (r + i) := by
  have hs := Finset.sum_le_sum_of_subset_of_nonneg (f := f)
    (Finset.range_mono (show N ≤ r + N by omega)) (fun _ _ _ ↦ bot_le)
  rw [Finset.sum_range_add] at hs
  refine hs.trans (add_le_add ?_ le_rfl)
  simpa using Finset.sum_le_sum (s := Finset.range r) fun i _ ↦ hf i

private theorem suffix_bound {f : ℕ → ℝ≥0∞} (hf : ∀ i, f i ≤ 1) (N r : ℕ) :
    (∑ i ∈ Finset.range N, f (r + i)) ≤ (∑ i ∈ Finset.range N, f i) + r := by
  have hs : (∑ i ∈ Finset.range N, f (r + i)) ≤ ∑ i ∈ Finset.range (r + N), f i := by
    rw [Finset.sum_range_add]
    exact le_add_self
  rw [add_comm r N, Finset.sum_range_add] at hs
  refine hs.trans (add_le_add le_rfl ?_)
  simpa using Finset.sum_le_sum (s := Finset.range r) fun i _ ↦ hf (N + i)

theorem average_rare {A : Set State} (ha : ∀ᶠ i in atTop, (τ i : Measure State) A = 0) :
    Tendsto (fun N ↦ (average τ N : Measure State) A) atTop (𝓝 0) := by
  obtain ⟨r, hr⟩ := eventually_atTop.mp ha
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (ratio_tendsto_zero r)
    (fun _ ↦ bot_le) fun N ↦ ?_
  rw [average_apply, ENNReal.ofReal_natCast]
  apply mul_le_mul_of_nonneg_left _ bot_le
  have he := prefix_bound (f := fun i ↦ (τ i : Measure State) A)
    (fun _ ↦ prob_le_one) (N + 1) r
  have hz (i : ℕ) : (τ (r + i) : Measure State) A = 0 := hr _ (Nat.le_add_right _ _)
  simpa only [hz, Finset.sum_const_zero, add_zero] using he


/-- The process is written in the reversed coordinates of the recovering law.
Increasing the time origin by one shifts the field by `(0,-1)`. -/
structure TimeTranslates (π : ProbabilityMeasure Environment) : Prop where
  marginal : ∀ n, (τ n).map weights = π
  spatial : ∀ n (i : ℤ), (τ n).map (shift (i, 0)) = τ n
  advance : ∀ n, (τ n).map (shift (0, -1)) = τ (n + 1)
  localRule : ∀ x, ∀ᶠ n in atTop, ∀ᵐ s ∂(τ n : Measure State), Update x s

theorem map_shift_shift (P : ProbabilityMeasure State) (x y : Site) :
    (P.map (shift x)).map (shift y) = P.map (shift (y + x)) := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map, Measure.map_map (continuous_shift y).measurable
    (continuous_shift x).measurable, Function.comp_def, shift_shift]

variable {τ} {π : ProbabilityMeasure Environment}

theorem TimeTranslates.translate (h : TimeTranslates τ π) (i : ℤ) (n k : ℕ) :
    (τ n).map (shift (i, -(k : ℤ))) = τ (n + k) := by
  induction k with
  | zero => simpa using h.spatial n i
  | succ k ih =>
    have he : (i, -((k + 1 : ℕ) : ℤ)) = ((0, -1) : Site) + (i, -(k : ℤ)) := by
      ext <;> simp
    rw [he, ← map_shift_shift, ih, h.advance, Nat.add_assoc]

theorem TimeTranslates.shift_index (h : TimeTranslates τ π) (z : Site) (i : ℕ) :
    (τ (z.2.toNat + i)).map (shift z) = τ ((-z.2).toNat + i) := by
  have hz : z + ((0, -(z.2.toNat : ℤ)) : Site) = (z.1, -((-z.2).toNat : ℤ)) := by
    ext <;> simp
    omega
  rw [add_comm _ i, ← h.translate 0 i z.2.toNat, map_shift_shift, hz, h.translate,
    add_comm _ i]

theorem TimeTranslates.average_marginal (h : TimeTranslates τ π) (N : ℕ) :
    (average τ N).map weights = π := by
  apply ProbabilityMeasure.toMeasure_injective
  refine Measure.ext fun A hA ↦ ?_
  rw [ProbabilityMeasure.map_apply' _ continuous_weights.measurable.aemeasurable hA,
    average_apply]
  have he (i : ℕ) : (τ i : Measure State) (weights ⁻¹' A) = (π : Measure Environment) A := by
    rw [← ProbabilityMeasure.map_apply' _ continuous_weights.measurable.aemeasurable hA,
      h.marginal]
  simp only [he, cancel_count]

/-- For each event, a vertical shift can lose only the terms at the end
of the time interval. The argument works for both signs of the shift. -/
theorem TimeTranslates.average_shift (h : TimeTranslates τ π) (z : Site) (N : ℕ)
    (A : Set State) (hA : MeasurableSet A) :
    (average τ N : Measure State) (shift z ⁻¹' A) ≤ (average τ N : Measure State) A +
      ((N + 1 : ℕ) : ℝ≥0∞)⁻¹ * ENNReal.ofReal (z.2.natAbs : ℝ) := by
  let a := z.2.toNat
  let b := (-z.2).toNat
  have hab : z.2.natAbs = a + b := by unfold a b; omega
  let f := fun i ↦ (τ i : Measure State) (shift z ⁻¹' A)
  let g := fun i ↦ (τ i : Measure State) A
  have he (i : ℕ) : f (a + i) = g (b + i) := by
    unfold f g a b
    rw [← ProbabilityMeasure.map_apply' _ (continuous_shift z).measurable.aemeasurable
      hA, h.shift_index]
  rw [average_apply, average_apply, ← mul_add, ENNReal.ofReal_natCast, hab, Nat.cast_add a b]
  apply mul_le_mul_of_nonneg_left _ bot_le
  have hs := prefix_bound (f := f) (fun _ ↦ prob_le_one) (N + 1) a
  simp only [he] at hs
  refine hs.trans ((add_le_add le_rfl
    (suffix_bound (f := g) (fun _ ↦ prob_le_one) (N + 1) b)).trans_eq ?_)
  rw [add_left_comm]

end LPP.Stationary

