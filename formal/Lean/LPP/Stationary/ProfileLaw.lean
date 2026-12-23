module

public import LPP.Stationary.Profile
public import LPP.Stationary.Average
import Mathlib.Tactic.Linarith

/-! # Joint laws of the finite-time profile and weights, pp. 34–35 -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology

namespace LPP.Stationary

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p q : ℝ}

def rawState (p q : ℝ) (ω : Environment) : State := fun x => (profile p q ω x, ω x)

def timeSite (n : ℕ) : Site := (0, -(n : ℤ))

def sample (p q : ℝ) (n : ℕ) (ω : Environment) : State :=
  shift (timeSite n) (rawState p q ω)

theorem measurable_sample (p q : ℝ) (n : ℕ) : Measurable (sample p q n) := by
  apply (continuous_shift (timeSite n)).measurable.comp
  exact Measurable.of_eval fun x =>
    (measurable_profile p q x).prodMk (measurable_pi_apply x)

theorem sample_spatial (p q : ℝ) (n : ℕ) (i : ℤ) (ω : Environment) :
    shift (i,0) (sample p q n ω) = sample p q n (translate (i,0) ω) := by
  unfold sample
  rw [shift_shift, add_comm ((i,0) : Site)]
  funext x
  apply Prod.ext
  · simp only [shift, increment, height, rawState, profile_translate, add_assoc]
    ring
  · simp only [weights, shift, rawState, translate, add_assoc]

theorem sample_advance (p q : ℝ) (n : ℕ) (ω : Environment) :
    shift (0,-1) (sample p q n ω) = sample p q (n + 1) ω := by
  have he : ((0,-1) : Site) + timeSite n = timeSite (n + 1) := by
    ext <;> simp [timeSite]
  rw [sample, shift_shift, he, sample]

theorem Optimal.update {ω : Environment} (ho : Optimal p q ω) (n : ℕ) (x : Site)
    (hx : x.2 < (n : ℤ)) : Update x (sample p q n ω) := by
  have he : east x + timeSite n = east (x + timeSite n) := by ext <;> simp [east, timeSite]
  have hn : north x + timeSite n = north (x + timeSite n) := by
    ext <;> simp [north, timeSite]
    omega
  have hy : (x + timeSite n).2 < 0 := by simp only [timeSite, Prod.snd_add]; omega
  simp only [Update, sample, height, weights, shift, increment, rawState, he, hn]
  rw [max_sub_sub_right, ho.recursion hy]
  ring

def iidLaw (μ : Measure ℝ) [IsProbabilityMeasure μ] : ProbabilityMeasure Environment :=
  ⟨iid μ, inferInstance⟩

def profileLaw (μ : Measure ℝ) [IsProbabilityMeasure μ] (p : ℝ) (n : ℕ) :
    ProbabilityMeasure State := (iidLaw μ).map (sample p (Shape.price μ p) n)

theorem profileLaw_val (μ : Measure ℝ) [IsProbabilityMeasure μ] (p : ℝ) (n : ℕ) :
    (profileLaw μ p n : Measure State) = (iid μ).map (sample p (Shape.price μ p) n) := rfl

theorem profile_translates (hμ : ConditionB μ) (hp : (∫ t, t ∂μ) < p) :
    TimeTranslates (profileLaw μ p) (iidLaw μ) where
  marginal n := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map, profileLaw_val, Measure.map_map
      continuous_weights.measurable (measurable_sample _ _ _)]
    exact (iid_translate μ (timeSite n)).map_eq
  spatial n i := by
    apply ProbabilityMeasure.toMeasure_injective
    have ht := iid_translate μ (i,0)
    rw [ProbabilityMeasure.toMeasure_map, profileLaw_val,
      Measure.map_map (continuous_shift _).measurable (measurable_sample _ _ _)]
    have he : shift (i,0) ∘ sample p (Shape.price μ p) n =
        sample p (Shape.price μ p) n ∘ translate (i,0) :=
      funext (sample_spatial _ _ n i)
    rw [he, ← Measure.map_map (measurable_sample _ _ _) ht.measurable, ht.map_eq]
  advance n := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map, profileLaw_val,
      Measure.map_map (continuous_shift _).measurable (measurable_sample _ _ _),
      Function.comp_def, sample_advance]
  localRule x := by
    filter_upwards [eventually_gt_atTop x.2.toNat] with n hn
    rw [profileLaw_val, ae_map_iff (measurable_sample _ _ _).aemeasurable
      (closed_update x).measurableSet]
    exact (ae_optimal hμ hp).mono fun ω ho => ho.update n x (by omega)

end LPP.Stationary
