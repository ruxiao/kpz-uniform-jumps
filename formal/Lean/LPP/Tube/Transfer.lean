module

public import LPP.Tube.TransferCover
import Mathlib.Tactic.Ring

/-!
# Transferring the deviation estimate to a contact direction, p. 48

The reference centers are spaced one width apart. Each test has the same
threshold shift. Enlarging the prefactor to at least one covers negative
shifted thresholds without changing the exponential rate.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace LPP.Tube

def transferConstant (L c C : ℝ) : ℝ :=
  ((⌊2*(2*L+1)⌋₊ : ℝ) + 1) * max 1 C * Real.exp (c^2*(4*L+1))

theorem transferConstant_pos (L c C : ℝ) : 0 < transferConstant L c C := by
  unfold transferConstant
  positivity

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]
  {m : ℤ} {w : ℕ} {ν ρ L p q A c C : ℝ}

/-- The final change of slope in (3.17). The sign of the score scale
does not enter this geometric comparison. -/
theorem deviation_transfer (hm : 0 < m) (hw : 0 < w) (hc : 0 < c)
    (hline : |(m:ℝ)*ν - m*ρ| ≤ L*w)
    (hν : ∀ γ z, 0 ≤ z →
      (iid μ).real (deviation m ν γ w p q A c z) ≤ C * Real.exp (-c*z))
    (γ z : ℝ) (_hz : 0 ≤ z) :
    (iid μ).real (deviation m ρ γ w p q A c z) ≤ transferConstant L c C * Real.exp (-c*z) := by
  have hall (b t : ℝ) : (iid μ).real (deviation m ν b w p q A c t) ≤
      max 1 C * Real.exp (-c*t) := by
    rcases le_total 0 t with ht | ht
    · exact (hν b t ht).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
    · exact measureReal_le_one.trans (one_le_mul_of_one_le_of_one_le (le_max_left _ _)
        (Real.one_le_exp (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hc.le) ht)))
  let s := Finset.range (⌊2*(2*L+1)⌋₊ + 1)
  let E (i : ℕ) := deviation m ν (γ + ((i:ℝ) - (2*L+1))*w) w p q A c (z - c*(4*L+1))
  refine (measureReal_mono (deviation_cover hm hw hc hline p q A γ z) (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le s E).trans ?_)
  refine (Finset.sum_le_sum (s := s) (f := fun i => (iid μ).real (E i))
    (g := fun _ => max 1 C * Real.exp (-c*(z - c*(4*L+1)))) (fun i _ => hall _ _)).trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul, show s.card = _ from Finset.card_range _,
    Nat.cast_add, Nat.cast_one, transferConstant,
    show -c*(z - c*(4*L+1)) = c^2*(4*L+1) + -c*z by ring, Real.exp_add]
  ring

end LPP.Tube
