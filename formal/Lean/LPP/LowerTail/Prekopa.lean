module

public import LPP.Vendor.KLS.BrunnMinkowski
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Analysis.Convex.Function

/-!
# Marginalization for Lemma 3.2, pp. 37–38

We extend the one-dimensional KLS inequality to nonnegative extended real
functions by truncation. This permits iteration by Tonelli even when a section
has infinite integral. The application to a finite maximum uses the variables
`uᵢ < 0` with density `exp (∑ i, uᵢ)`. It requires convexity of each transformed
quantile on that interval.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace LPP.LowerTail

section Line

private noncomputable def cut (n : ℕ) (a : ℝ≥0∞) : ℝ := (a ⊓ n).toReal

private theorem ofReal_cut (n : ℕ) (a : ℝ≥0∞) :
    ENNReal.ofReal (cut n a) = a ⊓ n :=
  ENNReal.ofReal_toReal (ne_top_of_le_ne_top (by simp) inf_le_right)

private theorem cut_le {a b c : ℝ≥0∞} {t : ℝ} (ht : 0 < t) (ht' : t < 1)
    (h : a ^ t * b ^ (1 - t) ≤ c) (n : ℕ) :
    cut n a ^ t * cut n b ^ (1 - t) ≤ cut n c := by
  have ht₁ := (sub_pos.mpr ht').le
  have hcut (d : ℝ≥0∞) : 0 ≤ cut n d := ENNReal.toReal_nonneg
  apply (ENNReal.ofReal_le_ofReal_iff (hcut c)).mp
  rw [ENNReal.ofReal_mul (Real.rpow_nonneg (hcut a) _),
    ← ENNReal.ofReal_rpow_of_nonneg (hcut a) ht.le,
    ← ENNReal.ofReal_rpow_of_nonneg (hcut b) ht₁,
    ofReal_cut, ofReal_cut, ofReal_cut]
  refine le_inf ((mul_le_mul' (ENNReal.rpow_le_rpow inf_le_left ht.le)
    (ENNReal.rpow_le_rpow inf_le_left ht₁)).trans h) ?_
  calc
    _ ≤ (n : ℝ≥0∞) ^ t * (n : ℝ≥0∞) ^ (1 - t) :=
      mul_le_mul' (ENNReal.rpow_le_rpow inf_le_right ht.le)
        (ENNReal.rpow_le_rpow inf_le_right ht₁)
    _ = _ := by
      rw [← ENNReal.rpow_add_of_nonneg _ _ ht.le ht₁]
      simp

private theorem lintegral_eq_iSup_min {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f x) = ⨆ n : ℕ, ∫⁻ x, f x ⊓ (n : ℝ≥0∞) := by
  rw [← lintegral_iSup (f := fun (n : ℕ) (x : ℝ) => f x ⊓ (n : ℝ≥0∞))
    (fun _ => hf.min measurable_const)
    (fun _ _ h x => inf_le_inf_left _ (Nat.cast_le.mpr h))]
  exact lintegral_congr fun x => by rw [← inf_iSup_eq, ENNReal.iSup_natCast, inf_top_eq]

/-- Proved. Prékopa–Leindler on the line for nonnegative extended real functions. -/
theorem prekopaLeindler_line {f g h : ℝ → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    {t : ℝ} (ht : 0 < t) (ht' : t < 1)
    (hfg : ∀ x y, f x ^ t * g y ^ (1 - t) ≤ h (t * x + (1 - t) * y)) :
    (∫⁻ x, f x) ^ t * (∫⁻ y, g y) ^ (1 - t) ≤ ∫⁻ z, h z := by
  have hstep (n : ℕ) : (∫⁻ x, f x ⊓ (n : ℝ≥0∞)) ^ t *
      (∫⁻ y, g y ⊓ (n : ℝ≥0∞)) ^ (1 - t) ≤ ∫⁻ z, h z := by
    have hcut {u : ℝ → ℝ≥0∞} (hu : Measurable u) :
        Measurable (fun x => cut n (u x)) := (hu.inf measurable_const).ennreal_toReal
    have hs := FunctionalInequalities.Probability.Line.prekopaLeindler
      (hcut hf) (hcut hg) (hcut hh) (fun _ => ENNReal.toReal_nonneg)
      (fun _ => ENNReal.toReal_nonneg) ht ht' (fun x y => cut_le ht ht' (hfg x y) n)
    simp only [ofReal_cut] at hs
    exact hs.trans (lintegral_mono fun _ => inf_le_left)
  have hm (u : ℝ → ℝ≥0∞) : Monotone fun n : ℕ => ∫⁻ x, u x ⊓ (n : ℝ≥0∞) :=
    fun _ _ h => lintegral_mono fun _ => inf_le_inf_left _ (Nat.cast_le.mpr h)
  have ht₁ := sub_pos.mpr ht'
  rw [lintegral_eq_iSup_min hf, lintegral_eq_iSup_min hg,
    ← ENNReal.orderIsoRpow_apply t ht, ← ENNReal.orderIsoRpow_apply (1 - t) ht₁,
    (ENNReal.orderIsoRpow _ _).map_iSup, (ENNReal.orderIsoRpow _ _).map_iSup, ENNReal.iSup_mul]
  refine iSup_le fun n => ?_
  rw [ENNReal.mul_iSup]
  exact iSup_le fun m => (mul_le_mul' (ENNReal.rpow_le_rpow (hm f (le_max_left n m)) ht.le)
    (ENNReal.rpow_le_rpow (hm g (le_max_right n m)) ht₁.le)).trans (hstep (max n m))

end Line

/-- Proved. Prékopa–Leindler for each finite number of real coordinates. -/
theorem prekopaLeindler_fin {n : ℕ} {f g h : (Fin n → ℝ) → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    {t : ℝ} (ht : 0 < t) (ht' : t < 1)
    (hfg : ∀ x y, f x ^ t * g y ^ (1 - t) ≤ h (fun i => t * x i + (1 - t) * y i)) :
    (∫⁻ x, f x) ^ t * (∫⁻ y, g y) ^ (1 - t) ≤ ∫⁻ z, h z := by
  induction n with
  | zero =>
    rw [Measure.volume_pi_eq_dirac (0 : Fin 0 → ℝ), lintegral_dirac, lintegral_dirac,
      lintegral_dirac]
    exact (hfg 0 0).trans_eq (congrArg h (Subsingleton.elim _ _))
  | succ n ih =>
    let e : ℝ × (Fin n → ℝ) ≃ᵐ (Fin (n + 1) → ℝ) :=
      (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0).symm
    have he : MeasurePreserving e volume volume :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm
    have hsplit {u : (Fin (n + 1) → ℝ) → ℝ≥0∞} (hu : Measurable u) :
        (∫⁻ z, u z) = ∫⁻ x, ∫⁻ y, u (e (x, y)) := by
      rw [← he.lintegral_comp hu]
      exact lintegral_prod _ (hu.comp e.measurable).aemeasurable
    rw [hsplit hf, hsplit hg, hsplit hh]
    refine prekopaLeindler_line (hf.comp e.measurable).lintegral_prod_right'
      (hg.comp e.measurable).lintegral_prod_right' (hh.comp e.measurable).lintegral_prod_right'
      ht ht' fun x y => ?_
    refine ih ((hf.comp e.measurable).comp measurable_prodMk_left)
      ((hg.comp e.measurable).comp measurable_prodMk_left)
      ((hh.comp e.measurable).comp measurable_prodMk_left) fun u v => ?_
    apply (hfg (e (x, u)) (e (y, v))).trans_eq
    apply congrArg h
    ext i
    cases i using Fin.cases <;>
      simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]

variable {n : ℕ}

/-- Proved. Integrating a log-concave density on sections of a convex set
preserves the multiplicative interpolation inequality. -/
theorem marginal_logConcave {ρ : (Fin n → ℝ) → ℝ≥0∞} (hm : Measurable ρ)
    (hρ : ∀ x y t, 0 < t → t < 1 →
      ρ x ^ t * ρ y ^ (1 - t) ≤ ρ (fun i => t * x i + (1 - t) * y i))
    {A : ℝ → Set (Fin n → ℝ)} (hA : ∀ r, MeasurableSet (A r))
    (hconv : ∀ r s x y t, x ∈ A r → y ∈ A s → 0 < t → t < 1 →
      (fun i => t * x i + (1 - t) * y i) ∈ A (t * r + (1 - t) * s))
    (r s t : ℝ) (ht : 0 < t) (ht' : t < 1) :
    (∫⁻ x in A r, ρ x) ^ t * (∫⁻ y in A s, ρ y) ^ (1 - t) ≤
      ∫⁻ z in A (t * r + (1 - t) * s), ρ z := by
  rw [← lintegral_indicator (hA r), ← lintegral_indicator (hA s),
    ← lintegral_indicator (hA _)]
  apply prekopaLeindler_fin (hm.indicator (hA r)) (hm.indicator (hA s))
    (hm.indicator (hA _)) ht ht'
  intro x y
  by_cases hx : x ∈ A r
  · by_cases hy : y ∈ A s
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hy,
        Set.indicator_of_mem (hconv r s x y t hx hy ht ht')]
      exact hρ x y t ht ht'
    · rw [Set.indicator_of_notMem hy, ENNReal.zero_rpow_of_pos (sub_pos.mpr ht'), mul_zero]
      exact zero_le
  · rw [Set.indicator_of_notMem hx, ENNReal.zero_rpow_of_pos ht, zero_mul]
    exact zero_le

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι]

/-- The multiplicative form of CDF log-concavity, including zero CDF values. -/
def CDFLogConcave (μ : Measure Ω) (X : Ω → ℝ) : Prop :=
  ∀ r s t : ℝ, 0 ≤ t → t ≤ 1 →
    μ.real {ω | X ω ≤ r} ^ t * μ.real {ω | X ω ≤ s} ^ (1 - t) ≤
      μ.real {ω | X ω ≤ t * r + (1 - t) * s}

/-- A nonempty finite maximum with coefficient rows `a` and offsets `b`. -/
noncomputable def affineMax (a : ι → Fin n → ℝ) (b : ι → ℝ) (w : Fin n → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun j => b j + ∑ i, a j i * w i)

theorem affineMax_le_iff {a : ι → Fin n → ℝ} {b : ι → ℝ} {w : Fin n → ℝ} {r : ℝ} :
    affineMax a b w ≤ r ↔ ∀ j, b j + ∑ i, a j i * w i ≤ r := by
  simp [affineMax, Finset.sup'_le_iff]

private theorem measurableSet_affineMax_le (a : ι → Fin n → ℝ) (b : ι → ℝ) (r : ℝ) :
    MeasurableSet {w | affineMax a b w ≤ r} := by
  simp only [affineMax_le_iff, Set.ofPred_forall]
  exact MeasurableSet.iInter fun _ => measurableSet_le (by fun_prop) measurable_const

/-- Proved. Nonnegative coefficients preserve the convexity of the transformed
quantiles, so the sublevels interpolate on the negative orthant. -/
theorem affineMax_interpolate {a : ι → Fin n → ℝ} {b : ι → ℝ} {φ : Fin n → ℝ → ℝ}
    (ha : ∀ j i, 0 ≤ a j i) (hφ : ∀ i, ConvexOn ℝ (Set.Iio 0) (φ i))
    {x y : Fin n → ℝ} {r s t : ℝ} (hx : ∀ i, x i < 0) (hy : ∀ i, y i < 0)
    (hr : affineMax a b (fun i => φ i (x i)) ≤ r)
    (hs : affineMax a b (fun i => φ i (y i)) ≤ s) (ht : 0 < t) (ht' : t < 1) :
    affineMax a b (fun i => φ i (t * x i + (1 - t) * y i)) ≤ t * r + (1 - t) * s := by
  have ht₁ := (sub_pos.mpr ht').le
  refine affineMax_le_iff.mpr fun j => ?_
  calc
    _ ≤ b j + ∑ i, a j i * (t * φ i (x i) + (1 - t) * φ i (y i)) := by
      refine add_le_add le_rfl (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (ha j i))
      exact (hφ i).2 (hx i) (hy i) ht.le ht₁ (by ring)
    _ = t * (b j + ∑ i, a j i * φ i (x i)) +
        (1 - t) * (b j + ∑ i, a j i * φ i (y i)) := by
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_left_comm (a j _)]
      ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (affineMax_le_iff.mp hr j) ht.le)
      (mul_le_mul_of_nonneg_left (affineMax_le_iff.mp hs j) ht₁)

/-- The joint law obtained by pushing the density `exp (∑ i, x i)` on the
negative orthant through the coordinate maps `φ i`. For Lemma 3.2 the maps
are `u ↦ Fᵢ⁻¹(exp u)`. -/
def HasQuantileLaw (μ : Measure Ω) (W : Ω → Fin n → ℝ) (φ : Fin n → ℝ → ℝ) : Prop :=
  ∀ B : Set (Fin n → ℝ), MeasurableSet B →
    μ (W ⁻¹' B) = ∫⁻ x in {x : Fin n → ℝ | (∀ i, x i < 0) ∧ (fun i => φ i (x i)) ∈ B},
      ENNReal.ofReal (Real.exp (∑ i, x i))

/-- Conditional CDF conclusion of Lemma 3.2. The input concerns the quantile
representation and its convexity. The density of the weights is unrestricted. -/
theorem affineMax_cdf_logConcave {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : Ω → Fin n → ℝ} {φ : Fin n → ℝ → ℝ} (hlaw : HasQuantileLaw μ W φ)
    (hm : ∀ i, Measurable (φ i)) (hφ : ∀ i, ConvexOn ℝ (Set.Iio 0) (φ i))
    {a : ι → Fin n → ℝ} (ha : ∀ j i, 0 ≤ a j i) (b : ι → ℝ) :
    CDFLogConcave μ (fun ω => affineMax a b (W ω)) := by
  let ρ (x : Fin n → ℝ) := ENNReal.ofReal (Real.exp (∑ i, x i))
  let A (r : ℝ) := {x : Fin n → ℝ | (∀ i, x i < 0) ∧
    affineMax a b (fun i => φ i (x i)) ≤ r}
  have hρ : Measurable ρ := by
    unfold ρ
    fun_prop
  have hlog : ∀ x y t, 0 < t → t < 1 →
      ρ x ^ t * ρ y ^ (1 - t) ≤ ρ (fun i => t * x i + (1 - t) * y i) := by
    intro x y t ht ht'
    unfold ρ
    rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ENNReal.ofReal_rpow_of_pos (Real.exp_pos _),
      ← Real.exp_mul, ← Real.exp_mul, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← Real.exp_add, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      mul_comm t, mul_comm (1 - t)]
  have hA (r : ℝ) : MeasurableSet (A r) := by
    have hmap : Measurable (fun x : Fin n → ℝ => fun i => φ i (x i)) :=
      measurable_pi_iff.mpr fun i => (hm i).comp (measurable_pi_apply i)
    have hd : MeasurableSet {x : Fin n → ℝ | ∀ i, x i < 0} := by
      rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun i => measurableSet_lt (measurable_pi_apply i) measurable_const
    exact hd.inter (hmap (measurableSet_affineMax_le a b r))
  have hconv : ∀ r s x y t, x ∈ A r → y ∈ A s → 0 < t → t < 1 →
      (fun i => t * x i + (1 - t) * y i) ∈ A (t * r + (1 - t) * s) := by
    intro r s x y t hx hy ht ht'
    refine ⟨fun i => ?_, affineMax_interpolate ha hφ hx.1 hy.1 hx.2 hy.2 ht ht'⟩
    exact add_neg (mul_neg_of_pos_of_neg ht (hx.1 i))
      (mul_neg_of_pos_of_neg (sub_pos.mpr ht') (hy.1 i))
  have hc (r : ℝ) : μ {ω | affineMax a b (W ω) ≤ r} = ∫⁻ x in A r, ρ x :=
    hlaw _ (measurableSet_affineMax_le a b r)
  intro r s t ht ht'
  rcases ht.eq_or_lt with rfl | ht
  · simp
  rcases ht'.eq_or_lt with rfl | ht'
  · simp
  simp only [measureReal_def, ENNReal.toReal_rpow, ← ENNReal.toReal_mul]
  apply ENNReal.toReal_mono (measure_ne_top μ _)
  rw [hc, hc, hc]
  exact marginal_logConcave hρ hlog hA hconv r s t ht ht'

open Filter
open scoped Topology

/-- Proved. The increasing limit of finite maxima has a log-concave CDF
whenever the finite maxima do. The hypothesis `hsub` identifies sublevel events
without imposing continuity of the limiting distribution. -/
theorem CDFLogConcave.of_increasing {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {Y : Ω → ℝ} (hX : ∀ m, CDFLogConcave μ (X m))
    (hm : ∀ m, Measurable (X m)) (hmono : Monotone X)
    (hsub : ∀ r, {ω | Y ω ≤ r} = ⋂ m, {ω | X m ω ≤ r}) : CDFLogConcave μ Y := by
  have hlim (r : ℝ) : Tendsto (fun m => μ.real {ω | X m ω ≤ r}) atTop
      (𝓝 (μ.real {ω | Y ω ≤ r})) := by
    rw [hsub]
    apply (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp
    refine tendsto_measure_iInter_atTop
      (fun m => (measurableSet_le (hm m) measurable_const).nullMeasurableSet) ?_
      ⟨0, measure_ne_top μ _⟩
    exact fun _ _ hmn ω hω => (hmono hmn ω).trans hω
  intro r s t ht ht'
  apply le_of_tendsto_of_tendsto'
    (((hlim r).rpow_const (.inr ht)).mul ((hlim s).rpow_const (.inr (sub_nonneg.mpr ht'))))
    (hlim _)
  exact fun m => hX m r s t ht ht'

end LPP.LowerTail
