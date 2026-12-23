module

public import LPP.Directional.EntranceBasic

/-!
# The free maximizer from an arbitrary column, pp. 48–49

The free problem depends only on the weight marginal. The maximizing
column is recorded in absolute coordinates in the original slab.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace LPP.Directional

open Stationary LowerTail Shape

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {ν : ProbabilityMeasure State}
  {m i y : ℤ} {p : ℝ}

theorem endpointValue_at (ω : Site → ℝ) (p q : ℝ) (hm : 0 < m) (hy : i ≤ y) :
    endpointValue ω p q hm hy =
      endpointValue (translate (i,0) ω) p q hm (sub_nonneg.mpr hy) := by
  have h : ((i,0) : Site) ≤ (y,m-1) := ⟨hy, by dsimp; omega⟩
  exact rowValue_translate ω p q hm h (by simp)

theorem translated_weights_preserving (hν : RecoveringLaw (iidLaw μ) ν) (i : ℤ) :
    MeasurePreserving (fun s => translate (i,0) (weights s)) (ν : Measure State) (iid μ) :=
  (iid_translate μ (i,0)).comp (hν.weights_preserving rfl)

private theorem zero_translate (ω : Site → ℝ) : translate (0,0) ω = ω := by
  funext v
  change ω (v + 0) = ω v
  rw [add_zero]

theorem optColumn_shift (p q : ℝ) (hm : 0 < m) (i : ℤ) (s : State) :
    optColumn p q hm i s = i + optColumn p q hm 0 (shift (i,0) s) := by
  simp only [optColumn, zero_translate, zero_add]
  rfl

theorem optScore_shift (p q : ℝ) (hm : 0 < m) (i : ℤ) (s : State) :
    optScore p q hm i s = optScore p q hm 0 (shift (i,0) s) := by
  simp only [optScore, zero_translate]
  rfl

@[simp] theorem optColumn_zero (p q : ℝ) (hm : 0 < m) (s : State) :
    optColumn p q hm 0 s = (freeTerminal p q hm (weights s) : ℤ) := by
  simp [optColumn, zero_translate]

@[simp] theorem optScore_zero (p q : ℝ) (hm : 0 < m) (s : State) :
    optScore p q hm 0 s = freeScore p q hm (weights s) := by
  simp [optScore, zero_translate]

theorem integrable_optScore (hμ : ConditionB μ) (hp : (∫ t, t ∂μ) < p)
    (hν : RecoveringLaw (iidLaw μ) ν) (hm : 0 < m) (i : ℤ) :
    Integrable (optScore p (price μ p) hm i) (ν : Measure State) :=
  ((translated_weights_preserving hν i).integrable_comp
    (measurable_freeScore ..).aestronglyMeasurable).mpr (freeScore_spec hμ hp hm).2.1

/-- The score is attained at Jᵢ and dominates every feasible endpoint score. -/
theorem ae_optScore (hμ : ConditionB μ) (hp : (∫ t, t ∂μ) < p)
    (hν : RecoveringLaw (iidLaw μ) ν) (hm : 0 < m) (i : ℤ) :
    ∀ᵐ s ∂(ν : Measure State),
      optScore p (price μ p) hm i s =
        endpointValue (weights s) p (price μ p) hm (optColumn_ge p (price μ p) hm i s) ∧
      ∀ (y : ℤ) (hy : i ≤ y),
        endpointValue (weights s) p (price μ p) hm hy ≤ optScore p (price μ p) hm i s := by
  have h := (translated_weights_preserving hν i).quasiMeasurePreserving
  filter_upwards [h.ae (freeTerminal_score hμ hp hm), h.ae (freeScore_spec hμ hp hm).1]
    with s he hf
  constructor
  · rw [endpointValue_at]
    simpa only [optColumn, optScore, add_sub_cancel_left] using he
  · intro y hy
    rw [endpointValue_at]
    have hu := (free_le_iff hf _).mp le_rfl (y-i).toNat
    simpa only [optScore, Int.toNat_of_nonneg (sub_nonneg.mpr hy)] using hu

end LPP.Directional
