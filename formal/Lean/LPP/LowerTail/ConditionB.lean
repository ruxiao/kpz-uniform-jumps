module

public import LPP.LowerTail.Product
public import LPP.Model.Quantile
public import Mathlib.Probability.Independence.Basic

/-!
# Lemma 3.2 for independent weights satisfying condition (B)

For each coordinate we use the transformed quantile from `LPP.Model.Quantile`.
Independence identifies the joint law with the finite product of the coordinate
laws, which may differ from one another.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace LPP.LowerTail

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {n : ℕ} {W : Fin n → Ω → ℝ} [Fintype ι] [Nonempty ι]

/-- Proved. Independence lifts the one-dimensional pushforward identities to
the joint quantile law on the original probability space. -/
theorem hasQuantileLaw_of_independent (hW : ∀ i, AEMeasurable (W i) P)
    (hind : iIndepFun W P) {φ : Fin n → ℝ → ℝ} (hm : ∀ i, Measurable (φ i))
    (hφ : ∀ i, ConditionB.negExp.map (φ i) = P.map (W i)) :
    HasQuantileLaw P (fun ω i => W i ω) φ := by
  have hp := hasQuantileLaw_pi (ν := ConditionB.negExp) rfl hm hφ
  intro B hB
  have hmW : AEMeasurable (fun ω i => W i ω) P := .of_eval hW
  rw [← Measure.map_apply_of_aemeasurable hmW hB, hind.map_fun_eq_pi_map hW]
  exact hp B hB

variable [IsProbabilityMeasure P]

/-- Proved. The CDF assertion of Lemma 3.2 on pp. 37–38 for arbitrary
independent weights whose individual laws satisfy condition (B). -/
theorem affineMax_cdf_logConcave_of_conditionB (hW : ∀ i, AEMeasurable (W i) P)
    (hind : iIndepFun W P) (hB : ∀ i, ConditionB (P.map (W i)))
    {a : ι → Fin n → ℝ} (ha : ∀ j i, 0 ≤ a j i) (b : ι → ℝ) :
    CDFLogConcave P (fun ω => affineMax a b (fun i => W i ω)) := by
  have hm (i : Fin n) := (hB i).measurable_logQuantile
  have hlaw := hasQuantileLaw_of_independent hW hind hm (fun i => (hB i).map_logQuantile)
  exact affineMax_cdf_logConcave hlaw hm (fun i => (hB i).convexOn_logQuantile) ha b

/-- Proved. The same CDF result stated on the product of the weight spaces. -/
theorem affineMax_cdf_logConcave_pi {μ : Fin n → Measure ℝ}
    [∀ i, IsProbabilityMeasure (μ i)] (hB : ∀ i, ConditionB (μ i))
    {a : ι → Fin n → ℝ} (ha : ∀ j i, 0 ≤ a j i) (b : ι → ℝ) :
    CDFLogConcave (Measure.pi μ) (affineMax a b) := by
  have hm (i : Fin n) := (hB i).measurable_logQuantile
  have hlaw := hasQuantileLaw_pi (ν := ConditionB.negExp) rfl hm (fun i => (hB i).map_logQuantile)
  exact affineMax_cdf_logConcave hlaw hm (fun i => (hB i).convexOn_logQuantile) ha b

end LPP.LowerTail
