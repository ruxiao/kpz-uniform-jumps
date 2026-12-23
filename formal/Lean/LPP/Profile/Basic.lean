module

public import LPP.Stationary.ProfileLaw
public import LPP.Stationary.Directions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Profiles in reversed station and layer coordinates, p. 52

The height at station `i` of layer `t` is the increment from `-site i t`
to the origin. A row is pinned by subtracting its value at station zero.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace LPP.Profile
open Stationary

abbrev Row := ℤ → ℝ

def H (t : ℤ) (s : State) : Row := fun i => increment s (-(site i t)) 0

def W (t : ℤ) (s : State) : Row := fun i => weights s (-(site i t))

def update (w h : Row) : Row := fun i => w i + max (h (i - 1)) (h i)

def pin (h : Row) : Row := fun i => h i - h 0

def pinned (t : ℤ) (s : State) : Row := pin (H t s)

def J (i : ℤ) (s : State) : ℝ := H 0 s (i + 1) - H 0 s i

def Z (d : ℝ) (i : ℤ) (s : State) : ℝ := pinned 0 s i - d * i

def V (ν : ProbabilityMeasure State) (d : ℝ) (k : ℤ) : ℝ :=
  ∫ s, (Z d k s) ^ 2 ∂(ν : Measure State)

/-- All weight rows strictly after `t`, with their original layer indices. -/
def future (t : ℤ) (s : State) (u : Ioi t) : Row := W u.val s

@[simp] theorem layer_neg_site (i t : ℤ) : layer (-(site i t)) = -t := by
  simp [site, layer]
  omega

theorem east_neg_site (i t : ℤ) :
    east (-(site i t)) = -(site (i - 1) (t - 1)) := by
  ext <;> simp only [site, east, Prod.fst_neg, Prod.snd_neg] <;> omega

theorem north_neg_site (i t : ℤ) :
    north (-(site i t)) = -(site i (t - 1)) := by
  ext <;> simp only [site, north, Prod.fst_neg, Prod.snd_neg]
  omega

@[fun_prop] theorem measurable_H (t : ℤ) : Measurable (H t) := by
  unfold H increment height
  fun_prop

@[fun_prop] theorem measurable_W (t : ℤ) : Measurable (W t) := by
  unfold W weights
  fun_prop

@[fun_prop] theorem measurable_update :
    Measurable (fun a : Row × Row => update a.1 a.2) := by
  unfold update
  fun_prop

@[fun_prop] theorem measurable_pin : Measurable pin := by
  unfold pin
  fun_prop

@[fun_prop] theorem measurable_pinned (t : ℤ) : Measurable (pinned t) :=
  measurable_pin.comp (measurable_H t)

@[fun_prop] theorem measurable_J (i : ℤ) : Measurable (J i) := by
  unfold J
  fun_prop

@[fun_prop] theorem measurable_Z (d : ℝ) (i : ℤ) : Measurable (Z d i) := by
  unfold Z
  fun_prop

@[fun_prop] theorem measurable_future (t : ℤ) : Measurable (future t) :=
  Measurable.of_eval fun u => measurable_W u.val

@[simp] theorem pin_zero (h : Row) : pin h 0 = 0 := sub_self _

@[simp] theorem pinned_zero (t : ℤ) (s : State) : pinned t s 0 = 0 := pin_zero _

@[simp] theorem H_zero (s : State) : H 0 s 0 = 0 := by
  simp [H, site, increment]
  exact sub_self _

@[simp] theorem pinned_layer_zero (s : State) : pinned 0 s = H 0 s := by
  funext i
  simp [pinned, pin]

@[simp] theorem Z_zero (d : ℝ) (s : State) : Z d 0 s = 0 := by
  simp [Z]

@[simp] theorem V_zero (ν : ProbabilityMeasure State) (d : ℝ) : V ν d 0 = 0 := by
  simp [V]

theorem H_sub_H (t u i j : ℤ) (s : State) :
    H t s i - H u s j = increment s (-(site i t)) (-(site j u)) := by
  simp [H, increment]

theorem pinned_eq_increment (t i : ℤ) (s : State) :
    pinned t s i = increment s (-(site i t)) (-(site 0 t)) :=
  H_sub_H t t i 0 s

theorem update_add_const (w h : Row) (a : ℝ) :
    update w (fun i => h i + a) = fun i => update w h i + a := by
  funext i
  simp only [update, max_add_add_right, add_assoc]

theorem pin_update_pin (w h : Row) : pin (update w (pin h)) = pin (update w h) := by
  funext i
  simp only [pin, update, sub_eq_add_neg, max_add_add_right]
  ring

theorem H_update_of_rule {s : State} (hs : ∀ x, Update x s) (t : ℤ) :
    H t s = update (W t s) (H (t - 1) s) := by
  funext i
  have h := hs (-(site i t))
  unfold Update at h
  rw [east_neg_site, north_neg_site] at h
  unfold H update W increment
  rw [max_sub_sub_right]
  linarith only [h]

variable {ν : ProbabilityMeasure State} {π : ProbabilityMeasure Environment}

theorem H_update (hν : RecoveringLaw π ν) :
    ∀ᵐ s ∂(ν : Measure State), ∀ t, H t s = update (W t s) (H (t - 1) s) :=
  hν.localRule.mono fun _ hs => H_update_of_rule hs

theorem pinned_update (hν : RecoveringLaw π ν) :
    ∀ᵐ s ∂(ν : Measure State), ∀ t, pinned t s = pin (update (W t s) (pinned (t - 1) s)) := by
  filter_upwards [H_update hν] with s hs t
  rw [pinned, hs t, pinned, pin_update_pin]

end LPP.Profile
