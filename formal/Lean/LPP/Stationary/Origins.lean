module

public import LPP.Stationary.Profile
public import LPP.Paths.Crossing
import Mathlib.Tactic.Linarith

/-!
# Comparison of origins in a finite number of rows, pp. 32–34

Coordinates have been reversed as in `Profile`. An output at column `i`
uses an origin `k ≥ i` in the boundary row. Both endpoints of the path
in the new rows are counted. All comparisons allow ties.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology

namespace LPP.Stationary

variable {ω : Environment} {s : ℕ} {i j k l : ℤ} {h h' : ℤ → ℝ} {v w v' w' : ℝ}

/-- The optimal score from the bottom of the new rows to column `k`
in the last new row, before adding the boundary value. -/
def originValue (ω : Environment) (hs : 0 < s) (hik : i ≤ k) : ℝ :=
  passage ω (x := (i, -(s : ℤ))) (y := (k, -1)) ⟨hik, by dsimp; omega⟩ + ω (k, -1)

/-- A finite, attained maximum over the admissible origins. The empty
sequence of updates leaves the boundary data unchanged. -/
def IsOutput (ω : Environment) (h : ℤ → ℝ) (s : ℕ) (i : ℤ) (v : ℝ) : Prop :=
  if hs : 0 < s then
    (∀ k : ℤ, ∀ hik : i ≤ k, originValue ω hs hik + h k ≤ v) ∧
    ∃ k : ℤ, ∃ hik : i ≤ k, v = originValue ω hs hik + h k
  else v = h i

@[simp] theorem isOutput_zero : IsOutput ω h 0 i v ↔ v = h i := by simp [IsOutput]

theorem isOutput_pos (hs : 0 < s) :
    IsOutput ω h s i v ↔
      (∀ k : ℤ, ∀ hik : i ≤ k, originValue ω hs hik + h k ≤ v) ∧
        ∃ k : ℤ, ∃ hik : i ≤ k, v = originValue ω hs hik + h k := by
  simp only [IsOutput, dite_eq_left hs]

theorem IsOutput.le (hv : IsOutput ω h s i v) (hs : 0 < s) (hik : i ≤ k) :
    originValue ω hs hik + h k ≤ v := ((isOutput_pos hs).mp hv).1 k hik

theorem IsOutput.attained (hv : IsOutput ω h s i v) (hs : 0 < s) :
    ∃ k : ℤ, ∃ hik : i ≤ k, v = originValue ω hs hik + h k :=
  ((isOutput_pos hs).mp hv).2

/-- At this output only the boundary values at columns at least `i` matter. -/
theorem IsOutput.mono (hv : IsOutput ω h s i v) (hw : IsOutput ω h' s i w)
    (hord : ∀ k ≥ i, h k ≤ h' k) : v ≤ w := by
  rcases s.eq_zero_or_pos with rfl | hs
  · rw [isOutput_zero.mp hv, isOutput_zero.mp hw]
    exact hord i le_rfl
  obtain ⟨k, hk, he⟩ := hv.attained hs
  rw [he]
  exact (add_le_add le_rfl (hord k hk)).trans (hw.le hs hk)

theorem IsOutput.unique (hv : IsOutput ω h s i v) (hw : IsOutput ω h s i w) : v = w :=
  le_antisymm (hv.mono hw fun _ _ ↦ le_rfl) (hw.mono hv fun _ _ ↦ le_rfl)

theorem IsOutput.congr (hv : IsOutput ω h s i v) (he : ∀ k ≥ i, h k = h' k) :
    IsOutput ω h' s i v := by
  rcases s.eq_zero_or_pos with rfl | hs
  · exact isOutput_zero.mpr ((isOutput_zero.mp hv).trans (he i le_rfl))
  refine (isOutput_pos hs).mpr ⟨fun k hk ↦ ?_, ?_⟩
  · rw [← he k hk]
    exact hv.le hs hk
  · obtain ⟨k, hk, hvk⟩ := hv.attained hs
    exact ⟨k, hk, by rw [← he k hk, hvk]⟩

theorem IsOutput.add_const (hv : IsOutput ω h s i v) (c : ℝ) :
    IsOutput ω (fun k ↦ h k + c) s i (v + c) := by
  rcases s.eq_zero_or_pos with rfl | hs
  · simp [isOutput_zero.mp hv]
  refine (isOutput_pos hs).mpr ⟨fun k hk ↦ ?_, ?_⟩
  · rw [← add_assoc]
    exact add_le_add (hv.le hs hk) le_rfl
  · obtain ⟨k, hk, hvk⟩ := hv.attained hs
    exact ⟨k, hk, by rw [← add_assoc, hvk]⟩

theorem IsOutput.abs_sub_le (hv : IsOutput ω h s i v) (hw : IsOutput ω h' s i w)
    {c : ℝ} (hc : ∀ k ≥ i, |h k - h' k| ≤ c) : |v - w| ≤ c := by
  rw [abs_sub_le_iff]
  constructor
  · rw [sub_le_iff_le_add']
    exact hv.mono (hw.add_const c) fun k hk ↦ sub_le_iff_le_add'.mp (abs_le.mp (hc k hk)).2
  · rw [sub_le_iff_le_add']
    exact hw.mono (hv.add_const c) fun k hk ↦ by linarith only [(abs_le.mp (hc k hk)).1]

/-- The same two paths with their tails exchanged. The weights of their
last vertices occur once on either side. -/
theorem origin_four_point (ω : Environment) (hs : 0 < s)
    (hij : i ≤ j) (hjl : j ≤ l) (hlk : l ≤ k) :
    originValue ω hs (hij.trans (hjl.trans hlk)) + originValue ω hs hjl ≤
      originValue ω hs (hij.trans hjl) + originValue ω hs (hjl.trans hlk) := by
  have ht : -(s : ℤ) ≤ -1 := by omega
  have hcross := passage_four_point ω (x := (i, -(s : ℤ))) (z := (j, -(s : ℤ)))
    (w := (l, -1)) (y := (k, -1)) ⟨hij, le_rfl⟩ ⟨hlk, le_rfl⟩
    ⟨hij.trans (hjl.trans hlk), ht⟩ ⟨hjl, ht⟩
  unfold originValue
  linarith only [hcross]

/-- If the chosen origins cross for a common input, exchanging them produces
another maximizing pair. No assumption about uniqueness is used. -/
theorem IsOutput.exchange (hv : IsOutput ω h s i v) (hw : IsOutput ω h s j w)
    (hs : 0 < s) (hij : i ≤ j) (hjl : j ≤ l) (hlk : l ≤ k)
    (hi : v = originValue ω hs (hij.trans (hjl.trans hlk)) + h k)
    (hj : w = originValue ω hs hjl + h l) :
    v = originValue ω hs (hij.trans hjl) + h l ∧
      w = originValue ω hs (hjl.trans hlk) + h k := by
  have hi' := hv.le hs (hij.trans hjl)
  have hj' := hw.le hs (hjl.trans hlk)
  have he := origin_four_point ω hs hij hjl hlk
  constructor <;> linarith only [hi, hj, hi', hj', he]

/-- The comparison at the beginning of p. 34. The difference of the two
outputs is nondecreasing in the reversed column coordinate whenever the
input difference is. -/
theorem IsOutput.compare (hv : IsOutput ω h s i v) (hw : IsOutput ω h s j w)
    (hv' : IsOutput ω h' s i v') (hw' : IsOutput ω h' s j w')
    (hij : i ≤ j) (hd : Monotone (fun k ↦ h' k - h k)) : v' - w' ≤ v - w := by
  rcases s.eq_zero_or_pos with rfl | hs
  · rw [isOutput_zero.mp hv, isOutput_zero.mp hw, isOutput_zero.mp hv', isOutput_zero.mp hw']
    have hb : h' i - h i ≤ h' j - h j := hd hij
    linarith only [hb]
  obtain ⟨k, hik, hi⟩ := hv'.attained hs
  obtain ⟨l, hjl, hj⟩ := hw.attained hs
  rcases le_total k l with hkl | hlk
  · have hb : h' k - h k ≤ h' l - h l := hd hkl
    linarith only [hi, hj, hv.le hs hik, hw'.le hs hjl, hb]
  · linarith only [hi, hj, hv.le hs (hij.trans hjl), hw'.le hs (hjl.trans hlk),
      origin_four_point ω hs hij hjl hlk]

end LPP.Stationary

