module

public import LPP.Profile.Basic
public import Mathlib.Probability.IdentDistrib
import Mathlib.Tactic.Ring

/-! # Stationary increments in station and layer coordinates, p. 52 -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory

namespace LPP.Profile
open Stationary

theorem neg_site_add (i t j u : ℤ) :
    -(site i t) + -(site j u) = -(site (i + j) (t + u)) := by
  ext <;> simp only [site, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg] <;> omega

theorem H_shift (i t j u : ℤ) (s : State) :
    H t (shift (-(site j u)) s) i = H (t + u) s (i + j) - H u s j := by
  rw [H_sub_H, H, shift_increment, neg_site_add, zero_add]

theorem W_shift (i t j u : ℤ) (s : State) :
    W t (shift (-(site j u)) s) i = W (t + u) s (i + j) := by
  change weights s (-(site i t) + -(site j u)) = _
  rw [neg_site_add]
  rfl

theorem pinned_shift (i t j u : ℤ) (s : State) :
    pinned t (shift (-(site j u)) s) i = H (t + u) s (i + j) - H (t + u) s j := by
  rw [pinned_eq_increment, shift_increment, neg_site_add, neg_site_add, zero_add, H_sub_H]

theorem J_shift (i j u : ℤ) (s : State) :
    J i (shift (-(site j u)) s) = H u s (i + j + 1) - H u s (i + j) := by
  rw [J, H_shift, H_shift, zero_add, add_right_comm, sub_sub_sub_cancel_right]

theorem Z_shift (d : ℝ) (i j : ℤ) (s : State) :
    Z d i (shift (-(site j 0)) s) = Z d (i + j) s - Z d j s := by
  simp only [Z, pinned_shift, pinned_layer_zero, add_zero, Int.cast_add]
  ring

variable {π : ProbabilityMeasure Environment} {ν : ProbabilityMeasure State}
variable (hν : RecoveringLaw π ν)
include hν

theorem identDistrib_shift {E : Type*} [MeasurableSpace E] {f : State → E}
    (hf : Measurable f) (j u : ℤ) :
    IdentDistrib (f ∘ shift (-(site j u))) f (ν : Measure State) (ν : Measure State) := by
  have h := hν.preserving (-(site j u))
  exact ⟨(hf.comp h.measurable).aemeasurable, hf.aemeasurable,
    by rw [← Measure.map_map hf h.measurable, h.map_eq]⟩

/-- Translating the origin in either space or time leaves the law of the
entire collection of increments to that origin unchanged. -/
theorem identDistrib_increments (j u : ℤ) :
    IdentDistrib (fun s t i => H (t + u) s (i + j) - H u s j)
      (fun s t => H t s) (ν : Measure State) (ν : Measure State) := by
  have h := identDistrib_shift hν (Measurable.of_eval (f := fun s t => H t s) measurable_H) j u
  have he : (fun s t => H t s) ∘ shift (-(site j u)) =
      fun s t i => H (t + u) s (i + j) - H u s j := by
    funext s t i
    exact H_shift i t j u s
  rwa [he] at h

theorem identDistrib_row (j u : ℤ) :
    IdentDistrib (fun s i => H u s (i + j) - H u s j)
      (H 0) (ν : Measure State) (ν : Measure State) := by
  have he : H 0 ∘ shift (-(site j u)) = fun s i => H u s (i + j) - H u s j := by
    funext s i
    simp only [Function.comp_apply, H_shift, zero_add]
  rw [← he]
  exact identDistrib_shift hν (measurable_H 0) j u

theorem identDistrib_pinned (t : ℤ) :
    IdentDistrib (pinned t) (H 0) (ν : Measure State) (ν : Measure State) := by
  change IdentDistrib (fun s i => H t s i - H t s 0) _ _ _
  simpa only [add_zero] using identDistrib_row hν 0 t

theorem identDistrib_J (i j t : ℤ) :
    IdentDistrib (fun s => H t s (i + j + 1) - H t s (i + j))
      (J i) (ν : Measure State) (ν : Measure State) := by
  simpa only [Function.comp_def, J_shift] using identDistrib_shift hν (measurable_J i) j t

theorem identDistrib_Z (d : ℝ) (i j : ℤ) :
    IdentDistrib (fun s => Z d (i + j) s - Z d j s)
      (Z d i) (ν : Measure State) (ν : Measure State) := by
  simpa only [Function.comp_def, Z_shift] using identDistrib_shift hν (measurable_Z d i) j 0

theorem integral_sq_Z_sub (d : ℝ) (i j : ℤ) :
    (∫ s, (Z d i s - Z d j s) ^ 2 ∂(ν : Measure State)) = V ν d (i - j) := by
  have h := (identDistrib_Z hν d (i - j) j).comp
    (show Measurable (fun x : ℝ => x ^ 2) by fun_prop)
  simpa only [V, Function.comp_apply, sub_add_cancel] using h.integral_eq

theorem V_neg (d : ℝ) (i : ℤ) : V ν d (-i) = V ν d i := by
  simpa only [Z_zero, zero_sub, neg_sq, V] using (integral_sq_Z_sub hν d 0 i).symm

end LPP.Profile
