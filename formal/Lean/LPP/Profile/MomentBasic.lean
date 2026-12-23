module

public import LPP.Profile.Law
public import LPP.Directional.Proposition
import Mathlib.Tactic.Ring

/-!
# The maximal estimate on the reversed antidiagonal, pp. 48 and 52

At a fixed layer a displacement `i-j` in station coordinates corresponds
to the opposite displacement in the direction `(1,-1)` on the lattice.
The difference of heights uses the increment in the reverse order.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace LPP.Profile
open Stationary Directional Shape

/-- The estimate (4.3) in the form provided by `directional_field`. -/
def MaxBound (μ : Measure ℝ) [IsProbabilityMeasure μ] (p : ℝ)
    (ν : ProbabilityMeasure State) (C : ℝ) : Prop :=
  ∀ x u : Site, u = (1,0) ∨ u = (0,1) ∨ u = (1,-1) →
    ∀ r : ℝ, 1 ≤ r → ∀ k : ℕ, eLpNorm (centeredMax p (price μ p) x u k) (ENNReal.ofReal r)
      (ν : Measure State) ≤ ENNReal.ofReal (C * r * Real.sqrt k)

/-- Maximum of the absolute deviations relative to station `j` on a finite
set of stations, with value zero for the empty set. -/
def blockMax (d : ℝ) (j : ℤ) (S : Finset ℤ) (h : Row) : ℝ :=
  ⨆ i : S, |h i - h j - d * ((i.val : ℝ) - j)|

@[fun_prop] theorem measurable_blockMax (d : ℝ) (j : ℤ) (S : Finset ℤ) :
    Measurable (blockMax d j S) := by
  unfold blockMax
  exact Measurable.iSup fun i => by fun_prop

theorem blockMax_nonneg (d : ℝ) (j : ℤ) (S : Finset ℤ) (h : Row) :
    0 ≤ blockMax d j S h :=
  Real.iSup_nonneg fun _ => abs_nonneg _

theorem le_blockMax (d : ℝ) (j : ℤ) {S : Finset ℤ} {i : ℤ} (hi : i ∈ S) (h : Row) :
    |h i - h j - d * ((i : ℝ) - j)| ≤ blockMax d j S h :=
  le_ciSup (Finite.bddAbove_range
    (fun k : S => |h k - h j - d * ((k.val : ℝ) - j)|)) ⟨i, hi⟩

theorem pinned_sub_eq_centered (p q : ℝ) (t i j : ℤ) (s : State) :
    pinned t s i - pinned t s j - (p - q) * ((i : ℝ) - j) =
      -centered p q (-(site j t)) (-(site j t) + (j - i) • ((1,-1) : Site)) s := by
  have he : -(site j t) + (j - i) • ((1,-1) : Site) = -(site i t) := by
    ext <;> simp [site]
    ring
  rw [he, centered_swap]
  simp only [pinned, pin, H, increment, neg_neg, centered,
    site, Prod.fst_neg, Prod.snd_neg, Prod.fst_sub, Prod.snd_sub, Int.cast_sub, Int.cast_neg]
  ring

theorem Z_eq_centered (p q : ℝ) (i : ℤ) (s : State) :
    Z (p - q) i s = -centered p q 0 (-i, i) s := by
  have he := pinned_sub_eq_centered p q 0 i 0 s
  simpa [Z, site, show ((0,0) : Site) = 0 from rfl] using he

theorem pinned_sub_le_centeredMax (p q : ℝ) (t j : ℤ) {k : ℕ} {i : ℤ}
    (hi : |i - j| ≤ (k : ℤ)) (s : State) :
    |pinned t s i - pinned t s j - (p - q) * ((i : ℝ) - j)| ≤
      centeredMax p q (-(site j t)) (1,-1) k s := by
  rw [pinned_sub_eq_centered, abs_neg]
  exact le_centeredMax _ _ _ _ (by rwa [abs_sub_comm]) s

theorem blockMax_le_centeredMax (p q : ℝ) (t j : ℤ) {k : ℕ} {S : Finset ℤ}
    (hS : ∀ i ∈ S, |i - j| ≤ (k : ℤ)) (s : State) :
    blockMax (p - q) j S (pinned t s) ≤ centeredMax p q (-(site j t)) (1,-1) k s :=
  Real.iSup_le (fun i => pinned_sub_le_centeredMax p q t j (hS _ i.property) s)
    (centeredMax_nonneg ..)

end LPP.Profile
