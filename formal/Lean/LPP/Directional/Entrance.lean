module

public import LPP.Directional.EntranceComparison
public import LPP.Stationary.Existence
import Mathlib.Tactic.Linarith

/-!
# The stationary realization of (4.4), pp. 48–49

Apply the conclusions of Lemma 3.1 to obtain first entrances and the two
variational bounds at once, keeping all the original increments on the
same probability space.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace LPP.Directional

open Stationary LowerTail Shape

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {ν : ProbabilityMeasure State} {p q : ℝ}

theorem integrable_increment (hi : ∀ v, Integrable (fromZero v) (ν : Measure State))
    (x y : Site) : Integrable (fun s => increment s x y) (ν : Measure State) := by
  have he : (fun s => increment s x y) = fun s => fromZero y s - fromZero x s := by
    funext s
    exact (eq_sub_iff_add_eq'.mpr (increment_add s 0 x y))
  rw [he]
  exact (hi y).sub (hi x)

theorem integrable_centered (hi : ∀ v, Integrable (fromZero v) (ν : Measure State))
    (p q : ℝ) (x y : Site) : Integrable (centered p q x y) (ν : Measure State) :=
  (integrable_increment hi x y).sub (integrable_const _)

theorem integral_centered (hi : ∀ v, Integrable (fromZero v) (ν : Measure State))
    (he : ∀ x y : Site, (∫ s, increment s x y ∂(ν : Measure State)) =
      p * (y - x).1 + q * (y - x).2) (x y : Site) :
    (∫ s, centered p q x y s ∂(ν : Measure State)) = 0 := by
  unfold centered
  rw [integral_sub (integrable_increment hi x y) (integrable_const _), he, integral_const,
    probReal_univ, one_smul, sub_self]

theorem integral_entryScore (hi : ∀ v, Integrable (fromZero v) (ν : Measure State))
    (he : ∀ x y : Site, (∫ s, increment s x y ∂(ν : Measure State)) =
      p * (y - x).1 + q * (y - x).2) (m i j : ℤ) :
    (∫ s, entryScore p q m i j s ∂(ν : Measure State)) = 0 :=
  integral_centered hi he _ _

theorem entryScore_shift (p q : ℝ) (m i j : ℤ) (s : State) :
    entryScore p q m 0 j (shift (i,0) s) = entryScore p q m i (j+i) s := by
  simp [entryScore, centered_shift, Prod.mk_add_mk]

/-- The two horizontal increments relating shifted starts on p. 49. -/
theorem entryScore_sub (p q : ℝ) (m i j : ℤ) (s : State) :
    entryScore p q m i (j+i) s - entryScore p q m 0 j s =
      centered p q (i,0) (0,0) s + centered p q (j,m) (j+i,m) s := by
  unfold entryScore
  linarith only [centered_add p q s (i,0) (0,0) (j,m),
    centered_add p q s (i,0) (j,m) (j+i,m)]

/-- The law from Lemma 3.1 satisfies the entrance representation for
every positive slab height and every initial column on one event. -/
theorem stationary_entrances (hμ : ConditionB μ) (hp : (∫ t, t ∂μ) < p) :
    ∃ ν : ProbabilityMeasure State, RecoveringLaw (iidLaw μ) ν ∧
      HorizontalMoments ν p (horizontalConstant (p+1)) ∧
      (∀ v, Integrable (fromZero v) (ν : Measure State)) ∧
      (∀ x y : Site, (∫ s, increment s x y ∂(ν : Measure State)) =
        p * (y - x).1 + price μ p * (y - x).2) ∧
      (∀ᵐ s ∂(ν : Measure State), ∀ (m : ℤ) (hm : 0 < m) (i : ℤ),
        Entrance p (price μ p) hm i s) := by
  obtain ⟨ν, hν, hh, hi, he, hd⟩ := stationary_increments hμ hp
  exact ⟨ν, hν, hh, hi, he, ae_entrance hμ hp hν hd⟩

end LPP.Directional
