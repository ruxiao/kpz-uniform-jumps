module

public import LPP.Profile.Basic
public import LPP.Directional.Entrance
import Mathlib.Tactic.Ring

/-! # Integrability and the drift along the antidiagonal, p. 52 -/

@[expose] public section
noncomputable section
open MeasureTheory

namespace LPP.Profile
open Stationary

variable {ν : ProbabilityMeasure State} {p q : ℝ}

section Integrability

variable (hi : ∀ x, Integrable (fromZero x) (ν : Measure State))
include hi

theorem integrable_H (t i : ℤ) :
    Integrable (fun s => H t s i) (ν : Measure State) :=
  Directional.integrable_increment hi _ _

theorem integrable_pinned (t i : ℤ) :
    Integrable (fun s => pinned t s i) (ν : Measure State) :=
  (integrable_H hi t i).sub (integrable_H hi t 0)

theorem integrable_J (i : ℤ) : Integrable (J i) (ν : Measure State) :=
  (integrable_H hi 0 (i + 1)).sub (integrable_H hi 0 i)

theorem integrable_Z (d : ℝ) (i : ℤ) : Integrable (Z d i) (ν : Measure State) :=
  (integrable_pinned hi 0 i).sub (integrable_const _)

end Integrability

variable (he : ∀ x y : Site, (∫ s, increment s x y ∂(ν : Measure State)) =
    p * (y - x).1 + q * (y - x).2)
include he

theorem integral_H_sub_H (t u i j : ℤ) :
    (∫ s, H t s i - H u s j ∂(ν : Measure State)) =
      (p - q) * (i - (j : ℝ)) + q * (t - (u : ℝ)) := by
  simp_rw [H_sub_H, he]
  simp only [site, Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg,
    Int.cast_sub, Int.cast_neg]
  ring

theorem integral_H (t i : ℤ) :
    (∫ s, H t s i ∂(ν : Measure State)) = (p - q) * i + q * t := by
  simpa using integral_H_sub_H he t 0 i 0

theorem integral_pinned (t i : ℤ) :
    (∫ s, pinned t s i ∂(ν : Measure State)) = (p - q) * i := by
  simpa [pinned, pin] using integral_H_sub_H he t t i 0

theorem integral_J (i : ℤ) : (∫ s, J i s ∂(ν : Measure State)) = p - q := by
  simpa [J] using integral_H_sub_H he 0 0 (i + 1) i

theorem integral_Z (hi : ∀ x, Integrable (fromZero x) (ν : Measure State)) (i : ℤ) :
    (∫ s, Z (p - q) i s ∂(ν : Measure State)) = 0 := by
  unfold Z
  rw [integral_sub (integrable_pinned hi 0 i) (integrable_const _), integral_pinned he,
    integral_const, probReal_univ, one_smul, sub_self]

end LPP.Profile
