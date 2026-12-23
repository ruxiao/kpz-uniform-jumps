module

public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A quantitative consequence of separated-start decorrelation, pp. 49–50

Integrating the two-point inequality gives a direct comparison between
the mean positive part and the distance of the two free scores. This
bypasses extracting a weakly convergent subsequence.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace LPP.Directional

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
  {U V : Ω → ℝ} {a C b κ : ℝ}

private theorem min_prob {u v : ℝ} (hu : u ≤ 33/34) (hu' : 0 ≤ u)
    (hv : v ≤ u) (hh : v ≤ u^2 + κ) (he : u ≤ C * Real.exp (-2*a))
    (_hκ : 0 ≤ κ) (hb : 0 ≤ b) (hk : κ*C ≤ b^2) :
    v ≤ 33/34*u + b * Real.exp (-a) := by
  by_cases hl : v ≤ 33/34*u
  · exact le_trans hl (le_add_of_nonneg_right (by positivity))
  have hp := sub_pos.mpr (lt_of_not_ge hl)
  have hx : v-33/34*u ≤ κ := by linarith only [hh,mul_le_mul_of_nonneg_right hu hu']
  have hy : v-33/34*u ≤ C*Real.exp (-2*a) := by linarith only [hv,he,hu']
  have hs : (v-33/34*u)^2 ≤ (b*Real.exp (-a))^2 := by
    have hz := mul_le_mul hy hx hp.le (hp.le.trans hy)
    rw [sq, mul_pow, sq (Real.exp _), ← Real.exp_add, show -a + -a = -2*a by ring]
    linarith only [hz,mul_le_mul_of_nonneg_right hk (Real.exp_pos (-2*a)).le]
  linarith only [le_of_sq_le_sq hs (by positivity)]

private theorem tail_integrable (h : ∀ t : ℝ, 0 < t →
    ν.real {ω | t < U ω} ≤ C * Real.exp (a*t)) (ha : a < 0) :
    IntegrableOn (fun t => ν.real {ω | t < U ω}) (Ioi (0:ℝ)) := by
  have hm : Antitone fun t => ν.real {ω | t < U ω} :=
    fun _ _ he => measureReal_mono fun _ hω => lt_of_le_of_lt he hω
  exact ((integrableOn_exp_mul_Ioi ha 0).const_mul C).mono_nonneg
    hm.measurable.aestronglyMeasurable (ae_of_all _ fun _ => measureReal_nonneg)
    (ae_restrict_of_forall_mem measurableSet_Ioi h)

theorem positive_min_bound (hi : Integrable U ν) (hj : Integrable V ν)
    (ha : 0 < a) (hκ : 0 ≤ κ) (hb : 0 ≤ b) (hk : κ*C ≤ b^2)
    (h0 : ν.real {ω | 0 < U ω} ≤ 33/34)
    (ht : ∀ t : ℝ, 0 < t → ν.real {ω | t < U ω} ≤ C * Real.exp (-2*a*t))
    (hd : ∀ t : ℝ, 0 < t → ν.real {ω | t < U ω ∧ t < V ω} ≤
      (ν.real {ω | t < U ω})^2 + κ) :
    (∫ ω, max 0 (min (U ω) (V ω)) ∂ν) ≤
      33/34 * (∫ ω, max 0 (U ω) ∂ν) + b/a := by
  let X (ω) := max 0 (U ω)
  let Y (ω) := max 0 (min (U ω) (V ω))
  have hx (t) (h : 0 < t) : {ω | t < X ω} = {ω | t < U ω} := by
    ext ω; simp [X, lt_max_iff, not_lt.mpr h.le]
  have hy (t) (h : 0 < t) : {ω | t < Y ω} = {ω | t < U ω ∧ t < V ω} := by
    ext ω; simp [Y, lt_max_iff, not_lt.mpr h.le, lt_min_iff]
  have hiX : Integrable X ν := (integrable_const _).sup hi
  have hiY : Integrable Y ν := (integrable_const _).sup (hi.inf hj)
  have hX : IntegrableOn (fun t => ν.real {ω | t < X ω}) (Ioi (0:ℝ)) :=
    tail_integrable (a := -2*a) (C := C) (by intros t h; rw [hx t h]; exact ht t h)
      (by linarith)
  have hY : IntegrableOn (fun t => ν.real {ω | t < Y ω}) (Ioi (0:ℝ)) := by
    refine tail_integrable (a := -2*a) (C := C) ?_ (by linarith)
    intro t h
    rw [hy t h]
    exact (measureReal_mono (s₁ := {ω | t < U ω ∧ t < V ω})
      (fun _ hω => hω.1)).trans (ht t h)
  have hw := (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0).const_mul b
  change (∫ ω, Y ω ∂ν) ≤ 33/34 * (∫ ω, X ω ∂ν) + b/a
  rw [hiY.integral_eq_integral_meas_lt (ae_of_all _ (fun _ => le_max_left ..)),
    hiX.integral_eq_integral_meas_lt (ae_of_all _ (fun _ => le_max_left ..))]
  refine (integral_mono_ae hY ((hX.const_mul (33/34)).add hw) ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with t ht'
    simp only [Pi.add_apply, hx t ht', hy t ht']
    change 0 < t at ht'
    have hu : ν.real {ω | t < U ω} ≤ 33/34 :=
      (measureReal_mono (fun _ hω => ht'.trans hω)).trans h0
    have hv := ht t ht'
    rw [mul_assoc] at hv
    rw [neg_mul]
    exact min_prob hu measureReal_nonneg (measureReal_mono fun _ hω => hω.1)
      (hd t ht') hv hκ hb hk
  · rw [integral_add' (hX.const_mul (33/34)) hw, integral_const_mul, integral_const_mul,
      integral_exp_mul_Ioi (neg_lt_zero.mpr ha), mul_zero, Real.exp_zero]
    ring

/-- If the scores exceed zero with probability at most 33/34, near equality
of the scores and approximate independence force a small absolute mean. -/
theorem decorrelation_bound (hi : Integrable U ν) (hj : Integrable V ν)
    (ha : 0 < a) (hκ : 0 ≤ κ) (hb : 0 ≤ b) (hk : κ*C ≤ b^2)
    (h0 : ν.real {ω | 0 < U ω} ≤ 33/34)
    (ht : ∀ t : ℝ, 0 < t → ν.real {ω | t < U ω} ≤ C * Real.exp (-2*a*t))
    (hd : ∀ t : ℝ, 0 < t → ν.real {ω | t < U ω ∧ t < V ω} ≤
      (ν.real {ω | t < U ω})^2 + κ) :
    (∫ ω, |U ω| ∂ν) ≤ 68*((∫ ω, |U ω - V ω| ∂ν) + b/a) - ∫ ω, U ω ∂ν := by
  let X (ω) := max 0 (U ω)
  let Y (ω) := max 0 (min (U ω) (V ω))
  have hx : Integrable X ν := (integrable_const _).sup hi
  have hy : Integrable Y ν := (integrable_const _).sup (hi.inf hj)
  have hh := positive_min_bound hi hj ha hκ hb hk h0 ht hd
  change (∫ ω, Y ω ∂ν) ≤ 33/34 * (∫ ω, X ω ∂ν) + b/a at hh
  have he : (∫ ω, X ω ∂ν) ≤ (∫ ω, Y ω ∂ν) + ∫ ω, |U ω - V ω| ∂ν := by
    have hi' : Integrable (fun ω => |U ω - V ω|) ν := (hi.sub hj).abs
    rw [← integral_add hy hi']
    refine integral_mono hx (hy.add (hi.sub hj).abs) fun ω => ?_
    change max 0 (U ω) ≤ max 0 (min (U ω) (V ω)) + |U ω - V ω|
    refine max_le (add_nonneg (le_max_left _ _) (abs_nonneg _)) ?_
    rcases le_total (U ω) (V ω) with h | h
    · rw [min_eq_left h]
      exact (le_max_right ..).trans (le_add_of_nonneg_right (abs_nonneg _))
    · rw [min_eq_right h]
      linarith only [le_max_right (0:ℝ) (V ω),le_abs_self (U ω-V ω)]
  have hi' : (∫ ω, |U ω| ∂ν) = 2*(∫ ω, X ω ∂ν) - ∫ ω, U ω ∂ν := by
    rw [← integral_const_mul, ← integral_sub (hx.const_mul _) hi]
    apply integral_congr_ae
    filter_upwards with ω
    change |U ω| = 2 * max 0 (U ω) - U ω
    rcases le_total 0 (U ω) with h | h
    · rw [abs_of_nonneg h,max_eq_right h]; ring
    · rw [abs_of_nonpos h,max_eq_left h]; ring
  linarith only [hi',he,hh]

end LPP.Directional
