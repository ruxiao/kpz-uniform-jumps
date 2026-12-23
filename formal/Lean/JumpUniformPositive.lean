import JumpUniformPriceBound
import JumpUniformShapeGap

noncomputable section
open Classical MeasureTheory Set Real ProbabilityTheory LPP LPP.Shape LPP.Landscape
open scoped ENNReal
namespace KpzJumpAudit

def cost (p : ℝ) : ℝ := ∫ t, (max 0 (t-p))^2 ∂uniformWeights

theorem cost_integrable (p : ℝ) : Integrable (fun t => (max 0 (t-p))^2) uniformWeights := by
  have hμ : ∀ᵐ t ∂uniformWeights, t ∈ Icc (0:ℝ) 1 := by
    rw [← uniform_support]
    exact Measure.support_mem_ae
  refine Integrable.of_mem_Icc 0 ((max 0 (1-p))^2) (by fun_prop) ?_
  filter_upwards [hμ] with t ht
  exact ⟨sq_nonneg _, pow_le_pow_left₀ (le_max_left _ _) (max_le_max le_rfl (sub_le_sub_right ht.2 _)) _⟩

theorem cost_nonneg (p : ℝ) : 0 ≤ cost p :=
  integral_nonneg fun _ => sq_nonneg _

theorem cost_antitone : Antitone cost := by
  intro p q hpq
  exact integral_mono (cost_integrable q) (cost_integrable p) fun t =>
    pow_le_pow_left₀ (le_max_left _ _) (max_le_max le_rfl (sub_le_sub_left hpq t)) 2

theorem cost_cap_pos : 0 < cost uniformShapeCap := by
  have hc := uniformShapeCap_lt_one
  have hpos : (0:ℝ) < uniformShapeCap := by
    unfold uniformShapeCap
    have h := Real.log_lt_sub_one_of_pos (show (0:ℝ)<2 by norm_num) (by norm_num : (2:ℝ)≠1)
    linarith
  unfold cost
  apply (integral_pos_iff_support_of_nonneg (fun t => sq_nonneg _) (cost_integrable _)).2
  have hsub : Ioo uniformShapeCap 1 ⊆ Function.support (fun t => (max 0 (t-uniformShapeCap))^2) := by
    intro t ht
    apply Function.mem_support.mpr
    rw [max_eq_right (sub_nonneg.mpr ht.1.le)]
    exact pow_ne_zero _ (sub_ne_zero.mpr ht.1.ne')
  have hmass : 0 < uniformWeights (Ioo uniformShapeCap 1) := by
    rw [uniformWeights, Measure.restrict_apply measurableSet_Ioo]
    have hi : Ioo uniformShapeCap 1 ∩ Icc 0 1 = Ioo uniformShapeCap 1 := by
      apply inter_eq_left.mpr
      intro t ht
      exact ⟨hpos.le.trans ht.1.le,ht.2.le⟩
    rw [hi,Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hc)
  exact hmass.trans_le (measure_mono hsub)

theorem uniform_insertion_gain_positive :
    ∃ c : ℝ, 0<c ∧ ∀ d : ℝ,
      c ≤ cost (label uniformWeights d) + cost (price uniformWeights (label uniformWeights d)) := by
  refine ⟨cost uniformShapeCap,cost_cap_pos,?_⟩
  intro d
  have h := (uniform_min_price d).trans uniform_diagonal_shape_gap
  rcases min_cases (label uniformWeights d) (price uniformWeights (label uniformWeights d)) with h1 | h2
  · rw [h1.1] at h
    exact (cost_antitone h).trans (le_add_of_nonneg_right (cost_nonneg _))
  · rw [h2.1] at h
    exact (cost_antitone h).trans (le_add_of_nonneg_left (cost_nonneg _))

#print axioms uniform_insertion_gain_positive
end KpzJumpAudit
