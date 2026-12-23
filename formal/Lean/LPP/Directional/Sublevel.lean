module

public import LPP.Directional.SublevelDyadic
public import LPP.Tube.Comparison
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lower bound on shape sublevel lengths, Proposition 4.1, p. 50

The squared cost scale is bounded by a multiple of the width. Combined
with the lower bound on the second moment scale times width, this controls
the cube of the width from below. The first dyadic crossing and (3.15)
convert the resulting estimate to the target level uniformly in price.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace LPP.Directional
open LowerTail Shape Tube

private theorem sublevel_cube {A u w m s d C H B l : ℝ}
    (hu : 0 ≤ u) (huA : u ≤ A) (hw : 0 ≤ w) (hm : 0 < m) (hs : 0 < s)
    (hd : 0 < d)
    (hmass : d*m ≤ u^2*w) (hA : A ≤ H * Real.sqrt w)
    (hl : s*m ≤ 2*C*A) (hwℓ : w ≤ B * (m*l)) :
    d*s^2 ≤ (2*C)^2 * H^4 * B^3 * l^3 := by
  have hA₂ : A^2 ≤ H^2*w := by
    have h := pow_le_pow_left₀ (hu.trans huA) hA 2
    rwa [mul_pow, Real.sq_sqrt hw] at h
  have hm' : d*m ≤ H^2*w*w :=
    hmass.trans (mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ hu huA 2).trans hA₂) hw)
  have hcube : d*m*A^2 ≤ H^4*w^3 :=
    (mul_le_mul hm' hA₂ (sq_nonneg _) (by positivity)).trans_eq (by ring)
  apply le_of_mul_le_mul_right _ (pow_pos hm 3)
  calc
    d*s^2*m^3 = d*m*(s*m)^2 := by ring
    _ ≤ d*m*(2*C*A)^2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (mul_pos hs hm).le hl 2) (mul_pos hd hm).le
    _ = (2*C)^2 * (d*m*A^2) := by ring
    _ ≤ (2*C)^2 * (H^4*w^3) := mul_le_mul_of_nonneg_left hcube (sq_nonneg _)
    _ ≤ (2*C)^2 * (H^4*(B*(m*l))^3) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw hwℓ 3) (by positivity)) (sq_nonneg _)
    _ = _ := by ring

private theorem rpow_two_thirds_le {s d K l : ℝ} (hs : 0 < s) (hd : 0 < d) (hK : 0 < K)
    (hl : 0 ≤ l) (h : d*s^2 ≤ K*l^3) :
    (d/K) ^ (1/3 : ℝ) * s ^ (2/3 : ℝ) ≤ l := by
  apply le_of_pow_le_pow_left₀ (n := 3) (by decide) hl
  rw [mul_pow, ← Real.rpow_mul_natCast (div_pos hd hK).le,
    ← Real.rpow_mul_natCast hs.le]
  norm_num
  rw [div_mul_eq_mul_div, div_le_iff₀ hK, mul_comm (l^3)]
  exact h

/-- Formula (4.2), with constants uniform for prices in the compact interval
and all sufficiently small positive levels. -/
theorem sublevel_lower {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : ConditionB μ)
    {p₀ p₁ : ℝ} (hp₀ : (∫ t, t ∂μ) < p₀) (hI : p₀ ≤ p₁)
    (hub : ∃ H : ℝ, 0 < H ∧ ∀ p ∈ Icc p₀ p₁, ∀ {m : ℤ} (hm : 0 < m),
      costScale μ p hm ≤ H * Real.sqrt (width μ p hm)) :
    ∃ c s₀ : ℝ, 0 < c ∧ 0 < s₀ ∧ ∀ p ∈ Icc p₀ p₁, ∀ s ∈ Ioc 0 s₀,
      c * s ^ (2/3 : ℝ) ≤ sublevelLength μ p s := by
  obtain ⟨H,hH,hb⟩ := hub
  obtain ⟨d,C,hd,hC,h⟩ := scale_bounds hμ hp₀ hI
  obtain ⟨B,_,_,hB,_,_,he⟩ := contact_estimates hμ hp₀ hI
  let K := (2*C)^2 * H^4 * B^3
  have hK : 0 < K := by unfold K; positivity
  refine ⟨(d/K)^(1/3 : ℝ), d/2, by positivity, by positivity, ?_⟩
  rintro p hp s ⟨hs,hs'⟩
  have hp' := hp₀.trans_le hp.1
  obtain ⟨m,hm,hl,hu⟩ := exists_sublevel_height (μ := μ) (p := p) (C := C) (H := H)
    (show s < d by linarith only [hs',hd]) hs
    (fun {_} hm => ⟨(h p hp hm hm le_rfl).1, (h p hp hm hm le_rfl).2.2.2.1, hb p hp hm⟩)
    (fun {_ _} hm hr hrm => (h p hp hm hr hrm).2.1)
  have hm' : 0 < (m:ℝ) := Int.cast_pos.mpr hm
  have hw : (width μ p hm:ℝ) ≤ B * (m * sublevelLength μ p s) :=
    (he p hp hm le_rfl).1.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (sublevelLength_mono hμ hp' hl) hm'.le) hB.le)
  exact rpow_two_thirds_le hs hd hK measureReal_nonneg
    (sublevel_cube (freeAbsMean_pos hμ hp' hm).le (freeAbsMean_le_scale hμ hp' hm)
      (Nat.cast_nonneg _) hm' hs hd (h p hp hm hm le_rfl).2.2.2.2 (hb p hp hm) hu hw)

end LPP.Directional
