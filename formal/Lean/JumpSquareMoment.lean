import JumpExpMoment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

noncomputable section
open MeasureTheory Set
namespace KpzJumpAudit

/-- Absolute two-sided exponential tail implies a uniform second moment;
we require integrability of the exponential (automatic for a bounded score). -/
theorem square_moment_from_exp_tail (r B : ℝ) (hr : 0 < r) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type} [MeasurableSpace Ω]
      (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℝ)
      (hi : Integrable (fun x => Real.exp (r/2*|X x|)) μ)
      (hX : Measurable X)
      (ht : ∀ z ≥ 1, μ.real {x | z < |X x|} ≤ B*Real.exp (-r*z)),
      Integrable (fun x => (X x)^2) μ ∧ (∫ x,(X x)^2 ∂μ) ≤ C := by
  obtain ⟨D,hD,hD'⟩ := half_rate_moment r B hr hB
  let k := (4/r)^2
  have hk : 0 < k := by unfold k; positivity
  refine ⟨k*D, mul_pos hk (by linarith), ?_⟩
  intro Ω _ μ _ X hi hX ht
  have hpt (x : Ω) : (X x)^2 ≤ k*Real.exp (r/2*|X x|) := by
    let t := r/4*|X x|
    have ht0 : 0 ≤ t := by unfold t; positivity
    have he : t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
    have hs := mul_le_mul he he ht0 (Real.exp_pos _).le
    have e1 : t*t = (r/4)^2*(X x)^2 := by
      unfold t
      rw [← sq_abs (X x)]
      ring
    have e2 : Real.exp t * Real.exp t = Real.exp (r/2*|X x|) := by
      rw [← Real.exp_add]
      congr 1
      unfold t
      ring
    rw [e1,e2] at hs
    have hh := mul_le_mul_of_nonneg_left hs hk.le
    have e3 : k*((r/4)^2*(X x)^2) = (X x)^2 := by
      unfold k
      field_simp
    rwa [e3] at hh
  have hj : Integrable (fun x => (X x)^2) μ :=
    (hi.const_mul k).mono' (hX.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]; exact hpt x)
  refine ⟨hj, (integral_mono hj (hi.const_mul k) hpt).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (hD' μ (fun x => |X x|) hi ht) hk.le

#print axioms square_moment_from_exp_tail
end KpzJumpAudit
