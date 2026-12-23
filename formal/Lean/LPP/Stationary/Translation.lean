module

public import LPP.Stationary.Travel
public import LPP.Stationary.OutputSegment
import Mathlib.Tactic.Linarith

/-!
# Integrated rewards for translating one column, pp. 32–34

The input height at column `r` varies from `h r` to `h (r-1) + 1`. The other
columns are fixed. The output is monotone and one-Lipschitz in this height,
so the length of this interval bounds the change in the output.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set

namespace LPP.Stationary

def segmentTravel (φ : ℝ → ℝ) (C : ℝ) (ω : Environment) (h : ℤ → ℝ) (s : ℕ) (i j r : ℤ) :=
  travel φ C (fun x => output ω (segment h r x) s i) (fun x => output ω (segment h r x) s j)
    (h r) (h (r-1) + 1)

variable {φ : ℝ → ℝ} {C : ℝ} {ω : Environment} {h : ℤ → ℝ} {s : ℕ} {i j r : ℤ}

theorem measurable_segmentTravel {Ω : Type*} [MeasurableSpace Ω]
    {W : Ω → Environment} {H : Ω → ℤ → ℝ}
    (hφ : Continuous φ) (hb : ∀ x, |φ x| ≤ C) (hw : Measurable W) (hh : Measurable H)
    (s : ℕ) (i j r : ℤ) :
    Measurable (fun a => segmentTravel φ C (W a) (H a) s i j r) := by
  have hm (k : ℤ) : Measurable (fun z : Ω × ℝ => output (W z.1) (segment (H z.1) r z.2) s k) :=
    measurable_output_comp (hw.comp measurable_fst)
      ((measurable_segment r).comp ((hh.comp measurable_fst).prodMk measurable_snd)) s k
  exact measurable_travel (I := fun a x => output (W a) (segment (H a) r x) s i)
    (J := fun a x => output (W a) (segment (H a) r x) s j) hφ hb
    (fun _ => continuous_output_segment ..) (fun _ => continuous_output_segment ..)
    (hm i) (hm j) ((measurable_pi_apply r).comp hh)
    (((measurable_pi_apply (r-1)).comp hh).add measurable_const)

theorem segmentTravel_nonneg (hb : ∀ x, |φ x| ≤ C) (hr : h r ≤ h (r-1) + 1) :
    0 ≤ segmentTravel φ C ω h s i j r := travel_nonneg hb _ _ hr

/-- Output at the start of the segment. The end of segment `r` is the start of `r-1`. -/
def segmentStart (ω : Environment) (h : ℤ → ℝ) (s : ℕ) (j r : ℤ) :=
  output ω (segment h r (h r)) s j

theorem segmentTravel_le (hφ : Continuous φ) (hm : Monotone φ) (hb : ∀ x, |φ x| ≤ C)
    (hr : h r ≤ h (r-1) + 1) :
    segmentTravel φ C ω h s i j r ≤
      (2 * C) * (segmentStart ω h s j (r-1) - segmentStart ω h s j r) := by
  have hu := abs_travel_le hφ hm hb (continuous_output_segment ω h r s i)
    (continuous_output_segment ω h r s j) (monotone_output_segment ..) (monotone_output_segment ..) hr
  rw [segment_join] at hu
  exact (le_abs_self _).trans hu

theorem abs_segmentTravel_le (hφ : Continuous φ) (hm : Monotone φ) (hb : ∀ x, |φ x| ≤ C)
    (hr : h r ≤ h (r-1) + 1) :
    |segmentTravel φ C ω h s i j r| ≤ (2 * C) * (h (r-1) + 1 - h r) := by
  refine (abs_travel_le hφ hm hb (continuous_output_segment ω h r s i)
    (continuous_output_segment ω h r s j) (monotone_output_segment ..)
    (monotone_output_segment ..) hr).trans ?_
  apply mul_le_mul_of_nonneg_left _ ((travel_test_nonneg hb 0 0).trans (travel_test_le hb 0 0))
  have hu := (lipschitzWith_output_segment ω h r s j).dist_le_mul (h (r-1) + 1) (h r)
  simp only [Real.dist_eq, NNReal.coe_one, one_mul, abs_of_nonneg (sub_nonneg.mpr hr)] at hu
  exact (le_abs_self _).trans hu

/-- Uniform bound on the translated length at a fixed row depth. -/
theorem Optimal.translation_bounds {p q : ℝ} (ho : Optimal p q ω)
    (hw : ∀ y, ω y ∈ Icc (0 : ℝ) 1) (hp : 0 ≤ p) (t : ℕ) (k : ℤ) :
    let g := fun l => profile p q ω (l, -(t : ℤ))
    g k ≤ g (k-1) + 1 ∧ g (k-1) + 1 - g k ≤ p + t + 1 := by
  have hk := ho.adjacent hw hp k t
  dsimp only
  constructor <;> linarith only [hk.1, hk.2]

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : ℝ}

theorem translation_price_nonneg (hμ : ConditionB μ) (hp : (∫ x, x ∂μ) < p) : 0 ≤ p := by
  have hm : ∀ᵐ t ∂μ, t ∈ Icc (0 : ℝ) 1 := by
    rw [← hμ.support]
    exact Measure.support_mem_ae
  exact (integral_nonneg_of_ae (hm.mono fun _ ht => ht.1)).trans hp.le

theorem integrable_segmentTravel (hμ : ConditionB μ) (hp : (∫ x, x ∂μ) < p)
    (hφ : Continuous φ) (hm : Monotone φ) (hb : ∀ x, |φ x| ≤ C)
    (t s : ℕ) (i j r : ℤ) :
    Integrable (fun ω => segmentTravel φ C (translate (0, -(t : ℤ)) ω)
      (fun k => profile p (Shape.price μ p) ω (k, -(t : ℤ))) s i j r) (iid μ) := by
  have hmeas := measurable_segmentTravel hφ hb (iid_translate μ (0, -(t : ℤ))).measurable
    (H := fun ω k => profile p (Shape.price μ p) ω (k, -(t : ℤ)))
    (Measurable.of_eval fun _ => measurable_profile ..) s i j r
  refine Integrable.of_bound hmeas.aestronglyMeasurable (2 * C * (p + t + 1)) ?_
  filter_upwards [ae_optimal hμ hp, hμ.ae_weights] with ω ho hw
  have hr := ho.translation_bounds hw (translation_price_nonneg hμ hp) t r
  rw [Real.norm_eq_abs]
  exact (abs_segmentTravel_le hφ hm hb hr.1).trans (mul_le_mul_of_nonneg_left hr.2
    ((travel_test_nonneg hb 0 0).trans (travel_test_le hb 0 0)))

end LPP.Stationary
