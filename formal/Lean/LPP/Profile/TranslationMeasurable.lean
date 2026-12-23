module

public import LPP.Profile.TranslationBasic

/-! # Measurability of the signed translation integrals, p. 53 -/

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace LPP.Profile
open Stationary

section Parametric

variable {Ω : Type*} [MeasurableSpace Ω] {a b : Ω → ℝ}

theorem measurable_intervalIntegral {f : Ω → ℝ → ℝ} (hf : Measurable (Function.uncurry f))
    (ha : Measurable a) (hb : Measurable b) :
    Measurable (fun ω => ∫ z in a ω..b ω, f ω z) := by
  have hm {l u : Ω → ℝ} (hl : Measurable l) (hu : Measurable u) :
      Measurable (fun ω => ∫ z in Ioc (l ω) (u ω), f ω z) := by
    let S : Set (Ω × ℝ) := {p | p.2 ∈ Ioc (l p.1) (u p.1)}
    have hS : MeasurableSet S := (measurableSet_lt (hl.comp measurable_fst) measurable_snd).inter
      (measurableSet_le measurable_snd (hu.comp measurable_fst))
    have h := ((hf.indicator hS).stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
    simp_rw [← integral_indicator measurableSet_Ioc]
    exact h
  exact (hm ha hb).sub (hm hb ha)

variable [TopologicalSpace Ω] [OpensMeasurableSpace Ω]

theorem measurable_lineIntegral {F J : Ω → ℝ → ℝ} (hf : Measurable (Function.uncurry F))
    (hj : Continuous (Function.uncurry J)) (ha : Measurable a) (hb : Measurable b) :
    Measurable (fun ω => lineIntegral (F ω) (J ω) (a ω) (b ω)) :=
  measurable_intervalIntegral (f := fun ω z => F ω z * deriv (J ω) z)
    (hf.mul (measurable_deriv_with_param hj)) ha hb

end Parametric

@[fun_prop] theorem continuous_pinned (t : ℤ) : Continuous (pinned t) := by
  unfold pinned pin H increment height
  fun_prop

@[fun_prop] theorem continuous_later (s : ℕ) : Continuous (later s) := by
  unfold later W weights
  fun_prop

@[fun_prop] theorem continuous_Qs_comp {Ω : Type*} [TopologicalSpace Ω]
    {w : Ω → ℕ → Row} {h : Ω → Row} (hw : Continuous w) (hh : Continuous h) (s : ℕ) :
    Continuous (fun a => Qs (w a) s (h a)) := by
  induction s with
  | zero => exact hh
  | succ s ih =>
    refine continuous_pi fun i => ?_
    exact ((continuous_apply i).comp ((continuous_apply s).comp hw)).add
      (((continuous_apply (i-1)).comp ih).max ((continuous_apply i).comp ih))

@[fun_prop] theorem continuous_segment {Ω : Type*} [TopologicalSpace Ω]
    {h : Ω → Row} {a z : Ω → ℝ} (x : ℤ) (hh : Continuous h)
    (ha : Continuous a) (hz : Continuous z) :
    Continuous (fun ω => segment (h ω) x (a ω) (z ω)) := by
  refine continuous_pi fun i => ?_
  by_cases hi : i < x
  · simp only [segment_left hi]
    fun_prop
  by_cases hi' : i = x
  · subst i
    simpa using hz
  simp only [segment_right (show x < i by omega)]
  fun_prop

theorem measurable_segmentIntegral {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
    [OpensMeasurableSpace Ω] {w : Ω → ℕ → Row} {h : Ω → Row} (hw : Continuous w)
    (hh : Continuous h) (j : ℤ) (s : ℕ) (x : ℤ) (a : ℝ)
    {T : Row → ℝ} (ht : Measurable T) :
    Measurable (fun ω => segmentIntegral (w ω) (h ω) j s x a T) := by
  have hq : Continuous (fun p : Ω × ℝ => Qs (w p.1) s (segment (h p.1) x a p.2)) :=
    continuous_Qs_comp (hw.comp continuous_fst)
      (continuous_segment x (hh.comp continuous_fst) continuous_const continuous_snd) s
  exact measurable_lineIntegral
    (F := fun ω z => T (Qs (w ω) s (segment (h ω) x a z)))
    (J := fun ω z => Qs (w ω) s (segment (h ω) x a z) j)
    (ht.comp hq.measurable) ((continuous_apply j).comp hq)
    ((continuous_apply x).comp hh).measurable
    (((continuous_apply (x+1)).comp hh).add continuous_const).measurable

theorem measurable_translateIntegral (j : ℤ) (s : ℕ) (a : ℝ)
    {T : Row → ℝ} (ht : Measurable T) :
    Measurable (translateIntegral j s a T) :=
  Finset.measurable_fun_sum _ fun x _ =>
    measurable_segmentIntegral (continuous_later s) (continuous_pinned _) j s x a ht

end LPP.Profile
