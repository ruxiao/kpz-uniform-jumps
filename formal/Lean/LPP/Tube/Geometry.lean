module

public import LPP.Tube.Basic
public import LPP.LowerTail.OuterGeometry
import Mathlib.Tactic.Linarith

/-!
# Geometry of the tube and the scale in (3.19), pp. 45–46

All possible lower connection columns fit in one deterministic interval.
The two terms of (3.18) then give a bound at scale `√D`.
-/

@[expose] public section
noncomputable section
open Set

namespace LPP.Tube
open LowerTail

/-- Vertices in the original rows at transverse distance at most `D * w` from `γ`. -/
def tube (m : ℤ) (ν γ D : ℝ) (w : ℕ) : Set Site :=
  {v | 0 ≤ v.2 ∧ v.2 < 2 * m ∧ |(v.1 : ℝ) - ν * v.2 - γ| ≤ D * w}

theorem tube_finite (m : ℤ) (ν γ D : ℝ) (w : ℕ) : (tube m ν γ D w).Finite := by
  let l (r : ℤ) : ℤ := ⌊γ + ν * r - D * w⌋
  let u (r : ℤ) : ℤ := ⌊γ + ν * r + D * w⌋
  refine ((finite_Ico 0 (2 * m)).biUnion fun r _ =>
    (finite_Icc (l r) (u r)).image (fun x => (x, r))).subset ?_
  rintro ⟨x, r⟩ ⟨hr, hrm, hx⟩
  refine mem_iUnion₂.mpr ⟨r, ⟨hr, hrm⟩, x, ?_, rfl⟩
  change |(x : ℝ) - ν * r - γ| ≤ D * w at hx
  rw [abs_le] at hx
  constructor
  · exact_mod_cast (Int.floor_le (γ + ν * r - D * w)).trans
      (show γ + ν * r - D * w ≤ (x : ℝ) by linarith only [hx])
  · exact Int.le_floor.mpr (by linarith only [hx])

variable {D C z : ℝ} {w W N : ℕ}

/-- For every start in the tube, choosing the transverse parameter equal to
its transverse coordinate gives a lower column in the same interval. -/
theorem tube_lowerOuterColumn_interval (m : ℤ) (ν γ : ℝ) (K : ℕ) (a : ℝ)
    (hD : 1 ≤ D) (hw : 0 < w) :
    ∃ b : ℤ, ∃ N : ℕ, (N : ℝ) + 1 ≤ 4 * D * w ∧
      ∀ v ∈ tube m ν γ D w,
        lowerOuterColumn ((v.1 : ℝ) - ν * v.2) K a ∈ Icc b (b + (N : ℤ)) := by
  let l := γ - D * w - K * a
  let u := γ + D * w - K * a
  have hw' : 1 ≤ (w : ℝ) := by exact_mod_cast (show 1 ≤ w from hw)
  have hwD : 1 ≤ D * w := one_le_mul_of_one_le_of_one_le hD hw'
  have hlu : l ≤ u := by unfold l u; linarith only [hwD]
  have hfloor : ⌊l⌋ ≤ ⌊u⌋ := Int.floor_mono hlu
  obtain ⟨N, hN⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hfloor)
  refine ⟨⌊l⌋, N, ?_, ?_⟩
  · have he : (⌊u⌋ : ℝ) - (⌊l⌋ : ℝ) = (N : ℝ) := by exact_mod_cast hN
    have hu := Int.floor_le u
    have hl := Int.lt_floor_add_one l
    have hdiff : u - l = 2 * D * w := by unfold l u; ring
    linarith only [he, hu, hl, hdiff, hwD]
  · intro v hv
    have hx := abs_le.mp hv.2.2
    rw [← hN, add_sub_cancel]
    exact ⟨Int.floor_mono (by unfold l; linarith only [hx]),
      Int.floor_mono (by unfold u; linarith only [hx])⟩

/-- If a window as in `tube_lowerOuterColumn_interval` has probability at least
`1/800`, (3.18) bounds its normalized threshold by a constant times `√D`. -/
theorem tube_scale_bound (hz : 0 < z) (hC : 1 ≤ C) (hD : 1 ≤ D)
    (hw : 0 < w) (hwW : w ≤ W) (hN : (N : ℝ) + 1 ≤ 4 * D * w)
    (htest : 1 / 800 ≤ C * (1 / z + ((N : ℝ) + 1) / (z ^ 2 * W))) :
    z ≤ 10000 * C * Real.sqrt D := by
  have hD' := Real.one_le_sqrt.mpr hD
  have hC' := zero_lt_one.trans_le hC
  have hs := Real.sqrt_nonneg D
  rcases le_total z (Real.sqrt D) with h | h
  · exact h.trans (le_mul_of_one_le_left hs (by linarith))
  have hW : 0 < (W : ℝ) := by exact_mod_cast hw.trans_le hwW
  have hsD : D ≤ Real.sqrt D * z := by
    simpa only [← sq, Real.sq_sqrt (zero_le_one.trans hD)] using
      mul_le_mul_of_nonneg_left h hs
  have hn : (N : ℝ) + 1 ≤ 4 * (Real.sqrt D * z) * W :=
    hN.trans (mul_le_mul (mul_le_mul_of_nonneg_left hsD (by norm_num))
      (Nat.cast_le.mpr hwW) (Nat.cast_nonneg w) (by positivity))
  have hh : ((N : ℝ) + 1) / (z ^ 2 * W) ≤ 4 * Real.sqrt D / z := by
    rw [div_le_div_iff₀ (by positivity) hz]
    linarith only [mul_le_mul_of_nonneg_right hn hz.le]
  have hp := htest.trans (mul_le_mul_of_nonneg_left
    (add_le_add (div_le_div_of_nonneg_right hD' hz.le) hh) hC'.le)
  rw [← add_div, ← mul_div_assoc, le_div_iff₀ hz] at hp
  linarith only [hp, hz]

end LPP.Tube
