module

public import LPP.LowerTail.Orthogonal
public import LPP.LowerTail.Stein
public import LPP.Shape.Strict
import Mathlib.Tactic.Linarith

/-!
# Visits to a marked vertex, p. 40

A piece includes its terminal vertex as well as its departure sites.
The event is defined by a countable union over terminal sites and paths.
The definition includes ties and does not require a path selection.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter

namespace LPP.LowerTail

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p q : ℝ} {m : ℤ} {ω : Site → ℝ}
  {z y : Site}

def visit (p q : ℝ) (hm : 0 < m) (z : Site) : Set (Site → ℝ) :=
  {ω | ∃ y : Site, ∃ a : Path 0 y, y.2 = m - 1 ∧
    a.rowScore ω p q = freeScore p q hm ω ∧ z ∈ insert y a.departureSites}

theorem measurableSet_visit (p q : ℝ) (hm : 0 < m) (z : Site) :
    MeasurableSet (visit p q hm z) := by
  have he : visit p q hm z = ⋃ y : Site, ⋃ a : Path 0 y,
      {ω | y.2 = m - 1 ∧ a.rowScore ω p q = freeScore p q hm ω ∧
        z ∈ insert y a.departureSites} := by
    ext ω
    simp [visit]
  rw [he]
  refine MeasurableSet.iUnion fun y ↦ MeasurableSet.iUnion fun a ↦ ?_
  have hs : Measurable (fun ω ↦ a.rowScore ω p q) :=
    ((a.measurable_departure.add (measurable_pi_apply y)).sub measurable_const).sub measurable_const
  by_cases hy : y.2 = m - 1
  · by_cases hz : z ∈ insert y a.departureSites
    · simp only [hy, hz, and_true, true_and]
      exact measurableSet_eq_fun hs (measurable_freeScore p q hm)
    · simp [hz]
  · simp [hy]

/-- The local summand after applying the scalar integration identity. -/
def visitReward (hμ : ConditionB μ) (p q : ℝ) (hm : 0 < m) (E : Finset ℤ)
    (z : Site) (a b : ℝ) (ω : Site → ℝ) : ℝ :=
  (visit p q hm z ∩ freeScore p q hm ⁻¹' Ioo a b).indicator
    (fun η ↦ mark p q m E z η * hμ.steinTau (η z)) ω

theorem visitReward_nonneg (hμ : ConditionB μ) (p q : ℝ) (hm : 0 < m) (E : Finset ℤ)
    (z : Site) (a b : ℝ) (ω : Site → ℝ) :
    0 ≤ visitReward hμ p q hm E z a b ω :=
  indicator_nonneg (fun _ _ ↦ mul_nonneg (mark_mem ..).1 (hμ.steinTau_nonneg _)) _

theorem visitReward_le (hμ : ConditionB μ) (p q : ℝ) (hm : 0 < m) (E : Finset ℤ)
    (z : Site) (a b : ℝ) (ω : Site → ℝ) :
    visitReward hμ p q hm E z a b ω ≤ hμ.steinTau (ω z) := by
  unfold visitReward indicator
  split
  · exact mul_le_of_le_one_left (hμ.steinTau_nonneg _) (mark_mem ..).2
  · exact hμ.steinTau_nonneg _

theorem measurable_visitReward (hμ : ConditionB μ) (p q : ℝ) (hm : 0 < m)
    (E : Finset ℤ) (z : Site) (a b : ℝ) :
    Measurable (visitReward hμ p q hm E z a b) :=
  ((measurable_mark p q m E z).mul
    (hμ.measurable_steinTau.comp (measurable_pi_apply z))).indicator
      ((measurableSet_visit p q hm z).inter ((measurable_freeScore p q hm) measurableSet_Ioo))

theorem integrable_steinTau_site (hμ : ConditionB μ) (z : Site) :
    Integrable (fun ω ↦ hμ.steinTau (ω z)) (iid μ) := by
  have he := measurePreserving_eval_infinitePi (fun _ : Site ↦ μ) z
  exact (he.integrable_comp hμ.measurable_steinTau.aestronglyMeasurable).mpr hμ.integrable_steinTau

theorem integrable_visitReward (hμ : ConditionB μ) (p q : ℝ) (hm : 0 < m)
    (E : Finset ℤ) (z : Site) (a b : ℝ) :
    Integrable (visitReward hμ p q hm E z a b) (iid μ) := by
  refine (integrable_steinTau_site hμ z).mono'
    (measurable_visitReward hμ p q hm E z a b).aestronglyMeasurable ?_
  filter_upwards with ω
  rw [Real.norm_eq_abs, abs_of_nonneg (visitReward_nonneg ..)]
  exact visitReward_le ..

theorem integrable_steinClip_marked (hμ : ConditionB μ) (p q : ℝ) (hm : 0 < m)
    (E : Finset ℤ) (z : Site) (a b : ℝ) :
    Integrable (fun ω ↦ steinClip a b (freeScore p q hm ω) * marked μ p q m E z ω)
      (iid μ) := by
  have hs := (lipschitzWith_steinClip a b).continuous.measurable.comp
    (measurable_freeScore p q hm)
  refine Integrable.of_bound (hs.mul (measurable_marked hμ p q m E z)).aestronglyMeasurable
    (max (b - a) 0) ?_
  filter_upwards with ω
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (steinClip_nonneg ..)]
  exact (mul_le_of_le_one_right (steinClip_nonneg ..)
    ((abs_marked_le ..).trans (mark_mem ..).2)).trans (steinClip_le ..)

end LPP.LowerTail

