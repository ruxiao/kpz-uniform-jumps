module

public import LPP.Shape.UniformPrice

/-!
# Passing increment estimates to weak limits, p. 35

Proved by the open set inequality for weak convergence applied to the
nonnegative continuous power of an increment. The integrable directions of
a stationary field form a subgroup, so moments on two edges suffice.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal

namespace LPP.Stationary

variable {π : ProbabilityMeasure Environment} {ν : ProbabilityMeasure State}
  {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : ℝ}

theorem continuous_increment (x y : Site) :
    Continuous (fun s ↦ increment s x y) := by
  unfold increment height
  fun_prop

theorem continuous_fromZero (x : Site) : Continuous (fromZero x) := continuous_increment _ _

theorem moment_bound_iff {r : ℝ} (hr : 0 < r) {f : State → ℝ} (hf : Continuous f)
    (P : ProbabilityMeasure State) (B : ℝ≥0∞) :
    eLpNorm f (ENNReal.ofReal r) (P : Measure State) ≤ B ↔
      (∫⁻ s, ENNReal.ofReal (|f s| ^ r) ∂(P : Measure State)) ≤ B ^ r := by
  rw [← ENNReal.rpow_le_rpow_iff hr,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hr).ne'
      ENNReal.ofReal_ne_top hf.aestronglyMeasurable, ENNReal.toReal_ofReal hr.le,
    ← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hr.ne', ENNReal.rpow_one]
  simp only [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr.le]

/-- Every uniform finite positive moment estimate passes to a weak limit with
the very same constant, including the first absolute moment. -/
theorem moment_bound_of_tendsto {τ : ℕ → ProbabilityMeasure State}
    (hlim : Tendsto τ atTop (𝓝 ν)) {r : ℝ} (hr : 0 < r) {f : State → ℝ} (hf : Continuous f)
    {B : ℝ≥0∞} (hb : ∀ n, eLpNorm f (ENNReal.ofReal r) (τ n : Measure State) ≤ B) :
    eLpNorm f (ENNReal.ofReal r) (ν : Measure State) ≤ B := by
  have hc : Continuous (fun s ↦ |f s| ^ r) := hf.abs.rpow_const fun _ ↦ Or.inr hr.le
  have ht := lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure
    (μ := (ν : Measure State)) (μs := fun i ↦ (τ i : Measure State)) hc
    (fun s ↦ Real.rpow_nonneg (abs_nonneg _) _)
    (fun _ hG ↦ ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim hG)
  refine (moment_bound_iff hr hf _ _).mpr (ht.trans ?_)
  refine liminf_le_of_le (by isBoundedDefault) fun b h ↦ ?_
  obtain ⟨n, hn⟩ := h.exists
  exact hn.trans ((moment_bound_iff hr hf _ _).mp (hb n))

/-- The estimate (3.2), with all real exponents and a constant depending on `r`. -/
def HorizontalMoments (ν : ProbabilityMeasure State) (p : ℝ) (C : ℝ → ℝ) : Prop :=
  ∀ r : ℝ, 1 ≤ r → ∀ n : ℕ, 0 < n →
    eLpNorm (fun s ↦ increment s 0 (n • (1, 0)) - n * p) (ENNReal.ofReal r)
      (ν : Measure State) ≤ ENNReal.ofReal (C r * Real.sqrt n)

theorem HorizontalMoments.first {C : ℝ → ℝ} (hC : HorizontalMoments ν p C)
    (n : ℕ) (hn : 0 < n) :
    eLpNorm (fun s ↦ increment s 0 (n • (1, 0)) - n * p) 1 (ν : Measure State) ≤
      ENNReal.ofReal (C 1 * Real.sqrt n) := by
  simpa only [ENNReal.ofReal_one] using hC 1 le_rfl n hn

theorem HorizontalMoments.integrable {C : ℝ → ℝ} (hC : HorizontalMoments ν p C) :
    Integrable (fromZero (1, 0)) (ν : Measure State) := by
  have hi : Integrable (fun s ↦ increment s 0 (1 • ((1, 0) : Site)) - (1 : ℕ) * p)
      (ν : Measure State) :=
    memLp_one_iff_integrable.mp ((hC.first 1 one_pos).trans_lt ENNReal.ofReal_lt_top)
  refine (hi.add (integrable_const p)).congr (Eventually.of_forall fun s ↦ ?_)
  simp [fromZero]

/-- No separate moment hypothesis is needed at a distant base point. -/
theorem RecoveringLaw.integrable_fromZero (h : RecoveringLaw π ν)
    (he : Integrable (fromZero (1, 0)) (ν : Measure State))
    (hn : Integrable (fromZero (0, 1)) (ν : Measure State)) (v : Site) :
    Integrable (fromZero v) (ν : Measure State) := by
  have htrans {u : Site} (hu : Integrable (fromZero u) (ν : Measure State)) (w : Site) :
      Integrable (fun s ↦ increment s w (u + w)) (ν : Measure State) := by
    simpa only [Function.comp_def, fromZero, shift_increment, zero_add] using
      ((h.preserving w).integrable_comp hu.aestronglyMeasurable).mpr hu
  let S : AddSubgroup Site := {
    carrier := {u | Integrable (fromZero u) (ν : Measure State)}
    zero_mem' := by
      refine (integrable_const (0 : ℝ)).congr (Eventually.of_forall fun s ↦ ?_)
      simp [fromZero, increment]
    add_mem' := by
      intro u w hu hw
      have hi : Integrable (fromZero w) (ν : Measure State) := hw
      exact (hi.add (htrans hu w)).congr (Eventually.of_forall fun s ↦ increment_add s _ _ _)
    neg_mem' := by
      intro u hu
      refine (htrans hu (-u)).neg.congr (Eventually.of_forall fun s ↦ ?_)
      simp [fromZero, increment] }
  have hv : v = v.1 • ((1, 0) : Site) + v.2 • ((0, 1) : Site) := by ext <;> simp
  change v ∈ S
  rw [hv]
  exact S.add_mem (S.zsmul_mem he _) (S.zsmul_mem hn _)


/-- Lemma 3.1 for an existing recovering law, conditional on (3.2) and
the first moment of the vertical edge. -/
theorem RecoveringLaw.conclusions (h : RecoveringLaw π ν) (hμ : ConditionB μ)
    (hm : (π : Measure Environment) = iid μ) (hp : (∫ x, x ∂μ) < p)
    {C : ℝ → ℝ} (hh : HorizontalMoments ν p C)
    (hv : Integrable (fromZero (0, 1)) (ν : Measure State)) :
    (∀ x y : Site, (∫ s, increment s x y ∂(ν : Measure State)) =
      p * (y - x).1 + Shape.price μ p * (y - x).2) ∧
    (∀ᵐ s ∂(ν : Measure State), ∀ γ, RecoveringPath s γ → ∀ z,
      AccumulationDirection γ z → 0 < z.2 ∧
        ∃ ρ ∈ Shape.contacts μ p, z = z.2 • (ρ, (1 : ℝ))) := by
  have hi := h.integrable_fromZero hh.integrable hv
  exact ⟨h.mean_increment hμ hm hi hp hh.first,
    (h.identification hμ hm hi hp hh.first).mono fun _ hs ↦ hs.2.2⟩

end LPP.Stationary

