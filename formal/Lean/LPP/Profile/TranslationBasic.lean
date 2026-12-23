module

public import LPP.Profile.GreenBasic
public import LPP.Profile.Marked
public import LPP.Profile.AncestorComposition
import Mathlib.Tactic.Ring

/-!
# Translating a row in increasing station order, pp. 53–54

The signed line integral respects the orientation from the old to the
new height even on a downward segment. Only the backward cone of the
output being differentiated contributes.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace LPP.Profile
open Stationary

/-- On segment `x` all entries strictly to its left have been translated. -/
def segment (h : Row) (x : ℤ) (a z : ℝ) : Row := fun i =>
  if i < x then h (i + 1) + a else if i = x then z else h i

/-- The linear test used for the variance and the positive lift, p. 54. -/
def Tk (d : ℝ) (k : ℤ) (h : Row) : ℝ := h 0 - h k + d * k

def segmentIntegral (w : ℕ → Row) (h : Row) (j : ℤ) (s : ℕ) (x : ℤ) (a : ℝ)
    (T : Row → ℝ) : ℝ :=
  lineIntegral (fun z => T (Qs w s (segment h x a z)))
    (fun z => Qs w s (segment h x a z) j) (h x) (h (x + 1) + a)

/-- The whole path integral before averaging. -/
def translateIntegral (j : ℤ) (s : ℕ) (a : ℝ) (T : Row → ℝ) (σ : State) : ℝ :=
  ∑ x ∈ Finset.Icc (j - s) j, segmentIntegral (later s σ) (pinned (-(s : ℤ)) σ) j s x a T

def M (ν : ProbabilityMeasure State) (j : ℤ) (s : ℕ) (a : ℝ) (T : Row → ℝ) : ℝ :=
  ∫ σ, translateIntegral j s a T σ ∂(ν : Measure State)

variable {i j x : ℤ} {s : ℕ} {a z : ℝ} {h : Row}

@[simp] theorem segment_at (h : Row) (x : ℤ) (a z : ℝ) :
    segment h x a z x = z := by simp [segment]

theorem segment_left (hi : i < x) : segment h x a z i = h (i + 1) + a :=
  ite_eq_left hi

theorem segment_right (hi : x < i) : segment h x a z i = h i := by
  simp [segment, hi.not_gt, hi.ne']

theorem segment_end (h : Row) (x : ℤ) (a : ℝ) :
    segment h x a (h (x + 1) + a) = segment h (x + 1) a (h (x + 1)) := by
  funext i
  simp only [segment]
  split_ifs <;> first | rfl | omega | subst_vars; rfl

theorem segment_add_const (h : Row) (x : ℤ) (a z c : ℝ) :
    segment (fun i => h i + c) x a (z + c) = fun i => segment h x a z i + c := by
  funext i
  simp only [segment]
  split_ifs <;> ring

theorem Tk_add_const (d : ℝ) (k : ℤ) (h : Row) (c : ℝ) :
    Tk d k (fun i => h i + c) = Tk d k h := by simp [Tk]

theorem segmentIntegral_outside (w : ℕ → Row) (h : Row) (hx : x ∉ Icc (j - s) j)
    (a : ℝ) (T : Row → ℝ) : segmentIntegral w h j s x a T = 0 := by
  have he : (fun z => Qs w s (segment h x a z) j) =
      fun _ : ℝ => Qs w s (segment h x a 0) j := by
    funext z
    refine (Qs_ancestor_congr (fun _ _ => Set.eqOn_refl ..) ?_).1
    intro i hi
    have hne : i ≠ x := by rintro rfl; exact hx hi
    simp [segment, hne]
  rw [segmentIntegral, he, lineIntegral_const]

theorem segmentIntegral_add_const (w : ℕ → Row) (h : Row) (j : ℤ) (s : ℕ) (x : ℤ) (a : ℝ)
    {T : Row → ℝ} (ht : ∀ (f : Row) (c : ℝ), T (fun i => f i + c) = T f) (c : ℝ) :
    segmentIntegral w (fun i => h i + c) j s x a T = segmentIntegral w h j s x a T := by
  unfold segmentIntegral
  rw [add_right_comm (h (x + 1)) c a, ← lineIntegral_shift]
  simp only [segment_add_const, Qs_add_const, ht]
  rw [lineIntegral_add_const]

theorem segmentIntegral_pin (w : ℕ → Row) (h : Row) (j : ℤ) (s : ℕ) (x : ℤ) (a : ℝ)
    {T : Row → ℝ} (ht : ∀ (f : Row) (c : ℝ), T (fun i => f i + c) = T f) :
    segmentIntegral w (pin h) j s x a T = segmentIntegral w h j s x a T :=
  segmentIntegral_add_const w h j s x a ht (-h 0)

theorem translateIntegral_eq_unpinned (j : ℤ) (s : ℕ) (a : ℝ)
    {T : Row → ℝ} (ht : ∀ (f : Row) (c : ℝ), T (fun i => f i + c) = T f) (σ : State) :
    translateIntegral j s a T σ =
      ∑ x ∈ Finset.Icc (j - s) j, segmentIntegral (later s σ) (H (-(s : ℤ)) σ) j s x a T := by
  exact Finset.sum_congr rfl fun _ _ => segmentIntegral_pin _ _ _ _ _ _ ht

end LPP.Profile
