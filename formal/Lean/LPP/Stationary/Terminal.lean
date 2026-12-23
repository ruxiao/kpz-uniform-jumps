module

public import LPP.Stationary.Translation
public import LPP.Stationary.ProfileTest
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith

/-!
# The last translation with no remaining row updates, p. 34

Only the segment at the observed column contributes. The first endpoint
increment uses the spatially translated sample and the second uses the
original sample. Translation invariance suffices for comparing their means.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology

namespace LPP.Stationary

variable {φ F : ℝ → ℝ} {C : ℝ} {ω : Environment} {h : ℤ → ℝ} {i j r : ℤ}

theorem segmentTravel_zero_of_ne (hφ : Continuous φ) (hm : Monotone φ)
    (hb : ∀ x, |φ x| ≤ C) (hr : h r ≤ h (r - 1) + 1) (hne : j ≠ r) :
    segmentTravel φ C ω h 0 i j r = 0 := by
  have h₁ := abs_travel_le hφ hm hb (continuous_output_segment ω h r 0 i)
    (continuous_output_segment ω h r 0 j) (monotone_output_segment ..)
    (monotone_output_segment ..) hr
  refine abs_nonpos_iff.mp (h₁.trans_eq ?_)
  simp only [output_zero, segment, hne, ite_false, sub_self, mul_zero]

theorem segmentTravel_zero_at (hφ : Continuous φ) (hm : Monotone φ)
    (hb : ∀ x, |φ x| ≤ C) (hd : ∀ x, HasDerivAt F (φ x) x)
    (hji : j < i) (hj : h j ≤ h (j - 1) + 1) :
    segmentTravel φ C ω h 0 i j j =
      C * (h (j - 1) + 1 - h j) -
        (F (h (j - 1) + 1 - h (i - 1) - 1) - F (h j - h (i - 1) - 1)) := by
  have hi : (fun x ↦ output ω (segment h j x) 0 i) = (fun _ ↦ h (i - 1) + 1) := by
    funext x
    simp [segment, hji.not_gt, hji.ne']
  have he : (fun x ↦ output ω (segment h j x) 0 j) = id := by
    funext x
    simp [segment]
  rw [segmentTravel, hi, he, travel_const_id hφ hm hb hd hj]
  simp only [← sub_sub]

private theorem integrable_primitive {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] {X : Ω → ℝ} (hx : Integrable X ν)
    (hd : ∀ x, HasDerivAt F (φ x) x) (hb : ∀ x, |φ x| ≤ C) :
    Integrable (fun a ↦ F (X a)) ν := by
  have hc : Continuous F := continuous_iff_continuousAt.mpr fun x ↦ (hd x).continuousAt
  refine ((hx.norm.const_mul C).add (integrable_const ‖F 0‖)).mono'
    (hc.comp_aestronglyMeasurable hx.aestronglyMeasurable) (Eventually.of_forall fun a ↦ ?_)
  have hl : ‖F (X a) - F 0‖ ≤ C * ‖X a - 0‖ :=
    (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
      (fun x _ ↦ (hd x).differentiableAt)
      (fun x _ ↦ by rw [(hd x).deriv, Real.norm_eq_abs]; exact hb x) (Set.mem_univ _) (Set.mem_univ _)
  rw [sub_zero] at hl
  exact (norm_le_norm_sub_add _ (F 0)).trans (add_le_add hl le_rfl)

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p q : ℝ}

/-- The mean change in the adjusted input along one segment includes the
one-unit correction. -/
theorem integral_translation_length (hμ : ConditionB μ) (hp : (∫ x, x ∂μ) < p)
    (n : ℕ) :
    (∫ ω, profile p (Shape.price μ p) ω (-1, -(n : ℤ)) + 1 -
      profile p (Shape.price μ p) ω (0, -(n : ℤ)) ∂iid μ) = p + 1 := by
  let q := Shape.price μ p
  have h₀ := integrable_profile hμ hp (0, -(n : ℤ))
  have h₁ := integrable_profile hμ hp (-1, -(n : ℤ))
  have he := integral_map_of_stronglyMeasurable (iid_translate μ (-1, 0)).measurable
    (μ := iid μ) (measurable_profile p q (0, -(n : ℤ))).stronglyMeasurable
  rw [(iid_translate μ (-1, 0)).map_eq] at he
  simp only [profile_translate, Prod.mk_add_mk, zero_add, add_zero, Int.cast_neg, Int.cast_one,
    mul_neg, mul_one, q] at he
  rw [integral_add h₁ (integrable_const _), integral_const, probReal_univ, one_smul] at he
  have hint : Integrable (fun ω ↦ profile p (Shape.price μ p) ω (-1, -(n : ℤ)) + 1)
      (iid μ) := h₁.add (integrable_const _)
  rw [integral_sub hint h₀, integral_add h₁ (integrable_const _),
    integral_const, probReal_univ, one_smul]
  linarith only [he]

/-- The observed column is zero. Translating the environment by one
column converts the upper endpoint into the length-`k+1` increment. -/
theorem segmentTravel_zero_sample (p q : ℝ) (n k : ℕ)
    (hφ : Continuous φ) (hm : Monotone φ) (hb : ∀ x, |φ x| ≤ C)
    (hd : ∀ x, HasDerivAt F (φ x) x)
    (hj : profile p q ω (0, -(n : ℤ)) ≤ profile p q ω (-1, -(n : ℤ)) + 1) :
    segmentTravel (fun x ↦ φ (x + (k + 1 : ℝ))) C ω
      (fun l ↦ profile p q ω (l, -(n : ℤ))) 0 ((k + 1 : ℕ) : ℤ) 0 0 =
    C * (profile p q ω (-1, -(n : ℤ)) + 1 - profile p q ω (0, -(n : ℤ))) -
      (F (horizontalInput (k + 1) (sample p q n (translate (-1, 0) ω))) -
        F (horizontalInput k (sample p q n ω))) := by
  have hc : Continuous (fun x ↦ φ (x + (k + 1 : ℝ))) :=
    hφ.comp (continuous_id.add continuous_const)
  have hmono : Monotone (fun x ↦ φ (x + (k + 1 : ℝ))) :=
    fun _ _ h ↦ hm (add_le_add h le_rfl)
  have hder (x : ℝ) : HasDerivAt (fun t ↦ F (t + (k + 1 : ℝ)))
      (φ (x + (k + 1 : ℝ))) x := HasDerivAt.comp_add_const x _ (hd _)
  rw [segmentTravel_zero_at hc hmono (fun x ↦ hb _) hder (by omega) (by simpa using hj),
    horizontalInput_sample, horizontalInput_sample]
  simp only [timeSite, profile_translate, Prod.mk_add_mk, zero_add, add_zero, zero_sub,
    Nat.cast_succ, add_sub_cancel_right, add_neg_cancel_right]
  congr 2 <;> congr 1 <;> ring

theorem integral_segmentTravel_zero (hμ : ConditionB μ) (hp : (∫ x, x ∂μ) < p)
    (n k : ℕ) (hφ : Continuous φ) (hm : Monotone φ) (hb : ∀ x, |φ x| ≤ C)
    (hd : ∀ x, HasDerivAt F (φ x) x) :
    (∫ ω, segmentTravel (fun x ↦ φ (x + (k + 1 : ℝ))) C ω
      (fun l ↦ profile p (Shape.price μ p) ω (l, -(n : ℤ))) 0 ((k + 1 : ℕ) : ℤ) 0 0 ∂iid μ) =
    C * (p + 1) - ∫ a, F (horizontalInput (k + 1) a) - F (horizontalInput k a)
      ∂(profileLaw μ p n : Measure State) := by
  let q := Shape.price μ p
  let D := fun ω ↦ profile p q ω (-1, -(n : ℤ)) + 1 - profile p q ω (0, -(n : ℤ))
  let X := fun j ω ↦ F (horizontalInput j (sample p q n ω))
  have hd' : Integrable (fun ω ↦ C * D ω) (iid μ) :=
    (((integrable_profile hμ hp (-1, -(n : ℤ))).add (integrable_const (1 : ℝ))).sub
      (integrable_profile hμ hp (0, -(n : ℤ)))).const_mul _
  have ht : MeasurePreserving (sample p q n) (iid μ)
      (profileLaw μ p n : Measure State) := ⟨measurable_sample _ _ _, rfl⟩
  have hf : Continuous F := continuous_iff_continuousAt.mpr fun x ↦ (hd x).continuousAt
  have hc (j : ℕ) : Continuous (fun a ↦ F (horizontalInput j a)) :=
    hf.comp (continuous_horizontalInput j)
  have hx (j : ℕ) : Integrable (X j) (iid μ) :=
    (ht.integrable_comp (hc j).aestronglyMeasurable).mpr
      (integrable_primitive (horizontalInput_integrable hμ hp n j) hd hb)
  have ht' := iid_translate μ (-1, 0)
  have hx' : Integrable (fun ω ↦ X (k + 1) (translate (-1, 0) ω)) (iid μ) :=
    (ht'.integrable_comp (hx _).aestronglyMeasurable).mpr (hx _)
  have hsub : Integrable (fun ω ↦ X (k + 1) (translate (-1, 0) ω) - X k ω) (iid μ) :=
    hx'.sub (hx k)
  have h₁ : (∫ ω, X (k + 1) (translate (-1, 0) ω) ∂iid μ) = ∫ ω, X (k + 1) ω ∂iid μ := by
    have hX : Measurable (X (k + 1)) := (hc _).measurable.comp ht.measurable
    have he := integral_map_of_stronglyMeasurable (μ := iid μ) ht'.measurable hX.stronglyMeasurable
    rw [ht'.map_eq] at he
    exact he.symm
  have h₂ : (∫ a, F (horizontalInput (k + 1) a) - F (horizontalInput k a)
      ∂(profileLaw μ p n : Measure State)) = ∫ ω, X (k + 1) ω - X k ω ∂iid μ :=
    integral_map_of_stronglyMeasurable ht.measurable
      ((hc (k + 1)).sub (hc k)).stronglyMeasurable
  calc
    _ = ∫ ω, C * D ω - (X (k + 1) (translate (-1, 0) ω) - X k ω) ∂iid μ := by
      apply integral_congr_ae
      filter_upwards [ae_optimal hμ hp, hμ.ae_weights] with ω ho hw
      exact segmentTravel_zero_sample p q n k hφ hm hb hd
        (ho.translation_bounds hw (translation_price_nonneg hμ hp) n 0).1
    _ = _ := by
      rw [integral_sub hd' hsub, integral_const_mul, integral_sub hx' (hx k), h₁,
        h₂, integral_sub (hx (k + 1)) (hx k)]
      exact congrArg (fun a ↦ C * a - _) (integral_translation_length hμ hp n)

/-- The comparison of the affine and final translations after all
intermediate rows have been removed. -/
def TerminalComparison (μ : Measure ℝ) [IsProbabilityMeasure μ] (p : ℝ) (n : ℕ) : Prop :=
  ∀ (k : ℕ) (φ : ℝ → ℝ) (C : ℝ), Continuous φ → Monotone φ → (∀ x, |φ x| ≤ C) →
    (p + 1) * (C - ∫ ω, φ (profile p (Shape.price μ p) ω (0, -(n : ℤ)) -
      profile p (Shape.price μ p) ω (((k + 1 : ℕ) : ℤ), -(n : ℤ)) + (k + 1 : ℝ)) ∂iid μ) ≤
      ∫ ω, segmentTravel (fun x ↦ φ (x + (k + 1 : ℝ))) C ω
        (fun l ↦ profile p (Shape.price μ p) ω (l, -(n : ℤ))) 0 ((k + 1 : ℕ) : ℤ) 0 0 ∂iid μ

theorem TerminalComparison.profileComparison {n : ℕ} (hc : TerminalComparison μ p n)
    (hμ : ConditionB μ) (hp : (∫ x, x ∂μ) < p) : ProfileComparison μ p n := by
  intro k F φ hd hφ hm hb
  obtain ⟨C, hb⟩ := hb
  have h := hc k φ C hφ hm hb
  rw [integral_segmentTravel_zero hμ hp n k hφ hm hb hd] at h
  have ht : (∫ a, φ (horizontalInput (k + 1) a) ∂(profileLaw μ p n : Measure State)) =
      ∫ ω, φ (profile p (Shape.price μ p) ω (0, -(n : ℤ)) -
        profile p (Shape.price μ p) ω (((k + 1 : ℕ) : ℤ), -(n : ℤ)) + (k + 1 : ℝ)) ∂iid μ := by
    have hf : Continuous (fun a ↦ φ (horizontalInput (k + 1) a)) :=
      hφ.comp (continuous_horizontalInput _)
    rw [profileLaw_val, integral_map_of_stronglyMeasurable (measurable_sample _ _ _)
      hf.stronglyMeasurable]
    simp only [horizontalInput_sample, timeSite, Nat.cast_succ]
  rw [ht]
  linarith only [h]

end LPP.Stationary

