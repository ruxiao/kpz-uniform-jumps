module

public import LPP.Directional.Decorrelation
public import LPP.Directional.Separated
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Free score versus a translate at a large separation, pp. 49–50 -/

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace LPP.Directional
open LowerTail Shape Stationary

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p₀ p₁ p c C : ℝ}
  {ν : ProbabilityMeasure State} {m : ℤ}

theorem optScore_abs_integral (hν : RecoveringLaw (iidLaw μ) ν) (p : ℝ) (hm : 0 < m)
    (i : ℤ) :
    (∫ s, |optScore p (price μ p) hm i s| ∂(ν : Measure State)) = freeAbsMean μ p hm := by
  have ht := translated_weights_preserving hν i
  have hm' : Measurable fun ω => |freeScore p (price μ p) hm ω| := by
    simpa only [Real.norm_eq_abs] using (measurable_freeScore p (price μ p) hm).norm
  have h := integral_map_of_stronglyMeasurable ht.measurable
    (μ := (ν : Measure State)) hm'.stronglyMeasurable
  rw [ht.map_eq] at h
  exact h.symm

theorem optScore_pos_prob (hμ : ConditionB μ) (hp : (∫ t, t ∂μ) < p)
    (hν : RecoveringLaw (iidLaw μ) ν) (hm : 0 < m) :
    (ν : Measure State).real {s | 0 < optScore p (price μ p) hm 0 s} ≤ 33/34 := by
  let U := freeScore p (price μ p) hm
  let E := {ω | 0 < U ω}
  have he : MeasurableSet E := measurableSet_lt measurable_const (measurable_freeScore ..)
  have hw := translated_weights_preserving hν 0
  refine (hw.measureReal_preimage he.nullMeasurableSet).le.trans ?_
  have hmass : 1/34 ≤ (iid μ).real Eᶜ := by
    refine (free_estimates hμ hp hm).2.2.2.trans (measureReal_mono ?_)
    intro ω hω
    change freeScore p (price μ p) hm ω ≤ -(freeAbsMean μ p hm /4) at hω
    exact not_lt.mpr (hω.trans (by linarith [freeAbsMean_pos hμ hp hm]))
  rw [probReal_compl_eq_one_sub he] at hmass
  linarith only [hmass]

theorem optScore_exp_upper (hμ : ConditionB μ) (hp : (∫ t, t ∂μ) < p)
    (hν : RecoveringLaw (iidLaw μ) ν) (hm : 0 < m)
    (ht : ∀ z : ℝ, 0 ≤ z →
      (iid μ).real {ω | z < |freeScore p (price μ p) hm ω| / costScale μ p hm} ≤
        C * Real.exp (-c*z)) (t : ℝ) (hlt : 0 < t) :
    (ν : Measure State).real {s | t < optScore p (price μ p) hm 0 s} ≤
      C * Real.exp (-2 * (c/(2*costScale μ p hm)) * t) := by
  let E := {ω | t < freeScore p (price μ p) hm ω}
  have he : MeasurableSet E := measurableSet_lt measurable_const (measurable_freeScore ..)
  have hw := translated_weights_preserving hν 0
  have ha := costScale_pos hμ hp hm
  have h := ht (t / costScale μ p hm) (by positivity)
  rw [show -2 * (c/(2*costScale μ p hm))*t = -c*(t/costScale μ p hm) by ring]
  refine (hw.measureReal_preimage he.nullMeasurableSet).le.trans ((measureReal_mono ?_).trans h)
  intro ω hω
  exact div_lt_div_of_pos_right ((show t < freeScore p (price μ p) hm ω from hω).trans_le
    (le_abs_self _)) ha

/-- For arbitrary relative error ε, a fixed L works simultaneously at all
heights and labels. -/
theorem separated_mean (hμ : ConditionB μ) (hp₀ : (∫ x, x ∂μ) < p₀)
    (hI : p₀ ≤ p₁) {ε : ℝ} (hε : 0 < ε) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {ν : ProbabilityMeasure State}, RecoveringLaw (iidLaw μ) ν →
      ∀ p ∈ Icc p₀ p₁, ∀ {m : ℤ} (hm : 0 < m) {l : ℤ}, L * width μ p hm ≤ (l:ℝ) →
      freeAbsMean μ p hm ≤
        68 * (∫ s, |optScore p (price μ p) hm 0 s - optScore p (price μ p) hm l s|
          ∂(ν : Measure State)) + ε * costScale μ p hm -
        ∫ s, optScore p (price μ p) hm 0 s ∂(ν : Measure State) := by
  obtain ⟨D,hD,hd⟩ := uniform_optScore_pair hμ hp₀ hI
  obtain ⟨c,C,hc,hC,ht⟩ := uniform_freeScore_tail hμ hp₀ hI
  let b := ε*c/136
  let L := max 1 (D*C / b^2)
  have hL : 1 ≤ L := le_max_left ..
  have hl := zero_lt_one.trans_le hL
  have hb : 0 < b := by unfold b; positivity
  have hk : D/L*C ≤ b^2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hl, mul_comm (b^2)]
    exact (div_le_iff₀ (sq_pos_of_pos hb)).mp (le_max_right ..)
  refine ⟨L,hL,?_⟩
  intro ν hν p hp m hm l hsep
  have hp' := hp₀.trans_le hp.1
  have ha := costScale_pos hμ hp' hm
  have h := decorrelation_bound (integrable_optScore hμ hp' hν hm 0)
    (integrable_optScore hμ hp' hν hm l)
    (show 0 < c/(2*costScale μ p hm) by positivity) (by positivity : 0 ≤ D/L)
    hb.le hk (optScore_pos_prob hμ hp' hν hm)
    (optScore_exp_upper hμ hp' hν hm (ht p hp hm))
    (fun t _ => hd hν p hp hm hL hsep t)
  rw [optScore_abs_integral hν p hm 0] at h
  refine h.trans_eq ?_
  rw [mul_add]
  have he : 68 * (b / (c/(2*costScale μ p hm))) = ε*costScale μ p hm := by
    unfold b
    field_simp
    ring
  rw [he]

end LPP.Directional
