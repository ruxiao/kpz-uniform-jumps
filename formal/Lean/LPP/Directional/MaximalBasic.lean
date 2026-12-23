module

public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Data.Fintype.Order
import Mathlib.Tactic.Linarith

/-!
# One subdivision in the maximal moment argument, p. 48

Each interval is divided into two equal intervals. The cost of taking the
larger of the two maxima in the `Lʳ` norm is at most `5/4` for `r ≥ 4`.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace LPP.Directional

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {r B : ℝ}

private theorem pow_eLpNorm_eq {f : Ω → ℝ} (hr : 0 < r) (hf : AEMeasurable f μ) :
    eLpNorm f (ENNReal.ofReal r) μ ^ r = ∫⁻ ω, ‖f ω‖ₑ ^ r ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hr).ne'
    ENNReal.ofReal_ne_top hf.aestronglyMeasurable, ENNReal.toReal_ofReal hr.le,
    ← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hr.ne', ENNReal.rpow_one]

theorem eLpNorm_max_le {f g : Ω → ℝ} (hr : 4 ≤ r)
    (hf : eLpNorm f (ENNReal.ofReal r) μ ≤ ENNReal.ofReal B)
    (hg : eLpNorm g (ENNReal.ofReal r) μ ≤ ENNReal.ofReal B) :
    eLpNorm (fun ω => max (f ω) (g ω)) (ENNReal.ofReal r) μ ≤
      ENNReal.ofReal (5 / 4 * B) := by
  have hfm : MemLp f (ENNReal.ofReal r) μ := hf.trans_lt ENNReal.ofReal_lt_top
  have hgm : MemLp g (ENNReal.ofReal r) μ := hg.trans_lt ENNReal.ofReal_lt_top
  have hr' : 0 < r := by linarith
  have hp : (2 : ℝ) ≤ (5 / 4 : ℝ) ^ r := by
    refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 5 / 4) hr)
    norm_num [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hp' : (2 : ℝ≥0∞) ≤ ENNReal.ofReal (5 / 4) ^ r := by
    rw [ENNReal.ofReal_rpow_of_nonneg (by norm_num) hr'.le]
    simpa using ENNReal.ofReal_le_ofReal hp
  rw [← ENNReal.rpow_le_rpow_iff hr',
    pow_eLpNorm_eq hr' (hfm.aemeasurable.max hgm.aemeasurable)]
  calc
    _ ≤ ∫⁻ ω, ‖f ω‖ₑ ^ r + ‖g ω‖ₑ ^ r ∂μ := by
      refine lintegral_mono fun ω => ?_
      rcases le_total (f ω) (g ω) with h | h
      · rw [max_eq_right h]
        exact le_add_self
      · rw [max_eq_left h]
        exact le_self_add
    _ ≤ ENNReal.ofReal B ^ r + ENNReal.ofReal B ^ r := by
      rw [lintegral_add_left' (hfm.aestronglyMeasurable.eNorm.pow_const r),
        ← pow_eLpNorm_eq hr' hfm.aemeasurable, ← pow_eLpNorm_eq hr' hgm.aemeasurable]
      exact add_le_add (ENNReal.rpow_le_rpow hf hr'.le) (ENNReal.rpow_le_rpow hg hr'.le)
    _ ≤ _ := by
      rw [← two_mul, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 5 / 4),
        ENNReal.mul_rpow_of_nonneg _ _ hr'.le]
      exact mul_le_mul_left hp' _

/-- The maximum distance from the value at `c` over an integer interval. -/
def intervalMax (X : ℤ → Ω → ℝ) (a b c : ℤ) (ω : Ω) :=
  ⨆ i : Icc a b, |X i ω - X c ω|

variable {X : ℤ → Ω → ℝ}

omit [MeasurableSpace Ω] in
theorem intervalMax_nonneg (X : ℤ → Ω → ℝ) (a b c : ℤ) (ω : Ω) :
    0 ≤ intervalMax X a b c ω :=
  Real.iSup_nonneg fun _ => abs_nonneg _

omit [MeasurableSpace Ω] in
theorem le_intervalMax (X : ℤ → Ω → ℝ) {a b i : ℤ} (c : ℤ) (hi : i ∈ Icc a b) (ω : Ω) :
    |X i ω - X c ω| ≤ intervalMax X a b c ω := by
  have : Finite (Icc a b) := (finite_Icc a b).to_subtype
  exact le_ciSup (Finite.bddAbove_range (fun j : Icc a b => |X j ω - X c ω|)) ⟨i, hi⟩

omit [MeasurableSpace Ω] in
theorem intervalMax_split (X : ℤ → Ω → ℝ) (a b c : ℤ) (ω : Ω) :
    intervalMax X a c a ω ≤
      max (intervalMax X a b a ω) (intervalMax X b c b ω) + |X b ω - X a ω| := by
  refine Real.iSup_le (fun i => ?_) (add_nonneg
    ((intervalMax_nonneg X a b a ω).trans (le_max_left _ _)) (abs_nonneg _))
  rcases le_total i.val b with h | h
  · exact ((le_intervalMax X a (show i.val ∈ Icc a b from ⟨i.property.1, h⟩) ω).trans
      (le_max_left _ _)).trans (le_add_of_nonneg_right (abs_nonneg _))
  · exact (abs_sub_le _ (X b ω) _).trans (add_le_add
      ((le_intervalMax X b (show i.val ∈ Icc b c from ⟨h, i.property.2⟩) ω).trans
        (le_max_right _ _)) le_rfl)

/-- An increment bound at one finite exponent gives all the measurability
needed for the maximal inequality, even if the process has a random offset. -/
theorem intervalMax_aemeasurable
    (h : ∀ (i : ℤ) (k : ℕ), 0 < k →
      eLpNorm (X (i + k) - X i) (ENNReal.ofReal r) μ ≤ ENNReal.ofReal (B * Real.sqrt k))
    (a b c : ℤ) : AEMeasurable (intervalMax X a b c) μ := by
  have hh (x y : ℤ) (hxy : x ≤ y) : AEMeasurable (X y - X x) μ := by
    rcases hxy.eq_or_lt with rfl | hxy
    · rw [sub_self]
      exact aemeasurable_const
    have hk : 0 < (y - x).toNat := by omega
    have hf : MemLp (X (x + (y - x).toNat) - X x) (ENNReal.ofReal r) μ :=
      (h x _ hk).trans_lt ENNReal.ofReal_lt_top
    rw [show x + ((y - x).toNat : ℤ) = y by omega] at hf
    exact hf.aemeasurable
  refine AEMeasurable.iSup (f := fun i : Icc a b => fun ω => |X i ω - X c ω|) ?_
  intro i
  rcases le_total c i.val with hi | hi
  · simpa only [Pi.sub_apply, Real.norm_eq_abs] using (hh c i hi).norm
  · simpa only [Pi.sub_apply, Real.norm_eq_abs, abs_sub_comm (X c _)] using (hh i c hi).norm

end LPP.Directional
