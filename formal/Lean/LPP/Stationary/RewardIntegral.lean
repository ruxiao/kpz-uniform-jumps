module

public import LPP.Stationary.RewardIntegralMeasurable
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Bounds and evaluation of the integrated crossing reward, pp. 32–33

Each level contributes only between the first and last output. This gives
an integrable majorant even if the curve has flat intervals. On a vertical
segment, integration recovers the increment of the primitive of the test.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace LPP.Stationary

variable {I J φ : ℝ → ℝ} {C a b t : ℝ}

theorem crossingReward_eq_zero_of_notMem {ψ : ℝ → ℝ} (hm : Monotone ψ)
    (hn : ∀ i, 0 ≤ ψ i) (hb : BddAbove (range ψ)) (hI : Monotone I) (hJ : Monotone J)
    (hab : a ≤ b) (ht : t ∉ Ioc (J a) (J b)) :
    crossingReward I J t ψ (Icc a b) b = 0 := by
  unfold crossingReward terminalReward
  by_cases h : J b < t
  · rw [ite_eq_left h, levelReward_end hm hn hb (right_mem_Icc.mpr hab)
      (fun _ hr => hI hr.2) h, sub_self]
  · rw [ite_eq_right h, sub_zero]
    refine le_antisymm (levelReward_le le_rfl ?_) (levelReward_nonneg _ _ _ _ hb)
    exact fun _ hr hx => (ht ⟨(hJ hr.1).trans_lt hx, not_lt.mp h⟩).elim

theorem crossingReward_le_indicator (hm : Monotone φ) (hb : ∀ x, |φ x| ≤ C)
    (hI : Monotone I) (hJ : Monotone J) (hab : a ≤ b) (t : ℝ) :
    crossingReward I J t (fun i => C - φ (t - i)) (Icc a b) b ≤
      (Ioc (J a) (J b)).indicator (fun _ => 2 * C) t := by
  by_cases ht : t ∈ Ioc (J a) (J b)
  · rw [indicator_of_mem ht]
    unfold crossingReward terminalReward
    rw [ite_eq_right (not_lt.mpr ht.2), sub_zero]
    exact levelReward_le ((travel_test_nonneg hb t 0).trans (travel_test_le hb t 0))
      (fun _ _ _ => travel_test_le hb t _)
  · rw [indicator_of_notMem ht, crossingReward_eq_zero_of_notMem (travel_test_mono hm C t)
      (travel_test_nonneg hb t) (travel_test_bdd hb t) hI hJ hab ht]

private theorem integrable_majorant (x y C : ℝ) :
    Integrable ((Ioc x y).indicator (fun _ => 2 * C)) volume :=
  (integrable_indicator_iff measurableSet_Ioc).2 (integrableOn_const measure_Ioc_lt_top.ne)

theorem integrable_crossingReward (hφ : Continuous φ) (hm : Monotone φ)
    (hb : ∀ x, |φ x| ≤ C) (hi : Continuous I) (hj : Continuous J)
    (hI : Monotone I) (hJ : Monotone J) (hab : a ≤ b) :
    Integrable (fun t : ℝ => crossingReward I J t (fun i => C - φ (t - i)) (Icc a b) b)
      volume := by
  have h := measurable_crossingReward (Ω := ℝ) (I := fun _ => I) (J := fun _ => J)
    (a := fun _ => a) (b := fun _ => b) hφ hb (fun _ => hi) (fun _ => hj)
    (fun _ hf => hi.measurable.comp hf) (fun _ hf => hj.measurable.comp hf)
    measurable_const measurable_const measurable_id
  refine (integrable_majorant (J a) (J b) C).mono' h.aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg
    (crossingReward_nonneg I J t (travel_test_bdd hb t) (right_mem_Icc.mpr hab))]
  exact crossingReward_le_indicator hm hb hI hJ hab t

theorem travel_nonneg (hb : ∀ x, |φ x| ≤ C) (I J : ℝ → ℝ) (hab : a ≤ b) :
    0 ≤ travel φ C I J a b :=
  integral_nonneg fun t =>
    crossingReward_nonneg I J t (travel_test_bdd hb t) (right_mem_Icc.mpr hab)

theorem abs_travel_le (hφ : Continuous φ) (hm : Monotone φ) (hb : ∀ x, |φ x| ≤ C)
    (hi : Continuous I) (hj : Continuous J) (hI : Monotone I) (hJ : Monotone J) (hab : a ≤ b) :
    |travel φ C I J a b| ≤ (2 * C) * (J b - J a) := by
  rw [abs_of_nonneg (travel_nonneg hb I J hab)]
  refine (integral_mono (integrable_crossingReward hφ hm hb hi hj hI hJ hab)
    (integrable_majorant (J a) (J b) C) (crossingReward_le_indicator hm hb hI hJ hab)).trans_eq ?_
  rw [integral_indicator_const _ measurableSet_Ioc, Real.volume_real_Ioc,
    max_eq_left (sub_nonneg.mpr (hJ hab)), smul_eq_mul, mul_comm]

/-- An integrable change in the output controls the integrated reward. -/
theorem integrable_travel {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {I J : Ω → ℝ → ℝ} {a b : Ω → ℝ} (hφ : Continuous φ)
    (hm : Monotone φ) (hb : ∀ x, |φ x| ≤ C)
    (hi : ∀ ω, Continuous (I ω)) (hj : ∀ ω, Continuous (J ω))
    (hI : Measurable (Function.uncurry I)) (hJ : Measurable (Function.uncurry J))
    (ha : Measurable a) (hb' : Measurable b)
    (hcurves : ∀ᵐ ω ∂μ, Monotone (I ω) ∧ Monotone (J ω) ∧ a ω ≤ b ω)
    (hint : Integrable (fun ω => J ω (b ω) - J ω (a ω)) μ) :
    Integrable (fun ω => travel φ C (I ω) (J ω) (a ω) (b ω)) μ := by
  refine (hint.const_mul (2 * C)).mono'
    (measurable_travel hφ hb hi hj hI hJ ha hb').aestronglyMeasurable ?_
  filter_upwards [hcurves] with ω hω
  rw [Real.norm_eq_abs]
  exact abs_travel_le hφ hm hb (hi ω) (hj ω) hω.1 hω.2.1 hω.2.2

/-- On a vertical segment, the lower endpoint decides whether a level is reached. -/
theorem crossingReward_const_id {ψ : ℝ → ℝ} (hm : Monotone ψ)
    (hn : ∀ i, 0 ≤ ψ i) (hb : BddAbove (range ψ)) (hab : a ≤ b) (i t : ℝ) :
    crossingReward (fun _ => i) id t ψ (Icc a b) b = (Ioc a b).indicator (fun _ => ψ i) t := by
  by_cases ht : t ∈ Ioc a b
  · rw [indicator_of_mem ht]
    unfold crossingReward terminalReward
    simp only [id_eq, ite_eq_right (not_lt.mpr ht.2), sub_zero]
    exact le_antisymm (levelReward_le (hn i) fun _ _ _ => le_rfl)
      (le_levelReward (I := fun _ => i) (J := id) (t := t) hb (left_mem_Icc.mpr hab) ht.1)
  · rw [indicator_of_notMem ht]
    exact crossingReward_eq_zero_of_notMem hm hn hb monotone_const monotone_id hab ht

theorem travel_const_id {F : ℝ → ℝ} (hφ : Continuous φ) (hm : Monotone φ)
    (hb : ∀ x, |φ x| ≤ C) (hd : ∀ x, HasDerivAt F (φ x) x) (hab : a ≤ b) (i : ℝ) :
    travel φ C (fun _ => i) id a b = C * (b - a) - (F (b - i) - F (a - i)) := by
  have he (t : ℝ) :
      crossingReward (fun _ => i) id t (fun u => C - φ (t - u)) (Icc a b) b =
        (Ioc a b).indicator (fun x => C - φ (x - i)) t := by
    rw [crossingReward_const_id (travel_test_mono hm _ _) (travel_test_nonneg hb _)
      (travel_test_bdd hb _) hab]
    by_cases ht : t ∈ Ioc a b
    · rw [indicator_of_mem ht, indicator_of_mem ht]
    · rw [indicator_of_notMem ht, indicator_of_notMem ht]
  unfold travel
  simp_rw [he]
  rw [integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_sub (f := fun _ => C) (g := fun x => φ (x - i))
      intervalIntegrable_const ((hφ.comp (continuous_id.sub continuous_const)).intervalIntegrable a b),
    intervalIntegral.integral_const, smul_eq_mul, mul_comm, intervalIntegral.integral_comp_sub_right,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (hφ.intervalIntegrable _ _)]

end LPP.Stationary
