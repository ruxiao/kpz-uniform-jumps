module

public import LPP.Directional.EntranceFree
public import LPP.Directional.EntranceVariational
import Mathlib.Tactic.Linarith

/-!
# Comparison of the two entrance locations, (4.4) and p. 49

The same realization serves every reference column. The optimizing columns
are allowed to depend on the whole configuration.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace LPP.Directional

open Stationary LowerTail Shape

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {ν : ProbabilityMeasure State}
  {m i j y : ℤ} {p q : ℝ} {s : State}

/-- The almost-sure facts needed at one height and from one starting column. -/
structure Entrance (p q : ℝ) {m : ℤ} (hm : 0 < m) (i : ℤ) (s : State) : Prop where
  updates : ∀ v, Update v s
  reaches : ∃ n, m ≤ (ray s (i,0) n).2
  opt_eq : optScore p q hm i s = endpointValue (weights s) p q hm (optColumn_ge p q hm i s)
  opt_ge : ∀ (y : ℤ) (hy : i ≤ y),
    endpointValue (weights s) p q hm hy ≤ optScore p q hm i s

namespace Entrance

variable {hm : 0 < m} (h : Entrance p q hm i s)

include h

theorem entry_eq (j : ℤ) :
    entryScore p q m i j s = endpointValue (weights s) p q hm (entryColumn_ge m i s) +
      boundaryScore p q m j (entryColumn m i s) s :=
  entryScore_eq h.updates p q hm j h.reaches

theorem entry_ge (j : ℤ) (hy : i ≤ y) :
    endpointValue (weights s) p q hm hy + boundaryScore p q m j y s ≤
      entryScore p q m i j s :=
  endpoint_add_boundary_le h.updates p q hm j hy

theorem sup_eq (j : ℤ) :
    entryScore p q m i j s = ⨆ y : Ici i,
      endpointValue (weights s) p q hm y.property + boundaryScore p q m j y.val s :=
  entryScore_eq_sup h.updates p q hm j h.reaches

theorem lower (hj : i ≤ j) :
    endpointValue (weights s) p q hm hj ≤ entryScore p q m i j s ∧
    endpointValue (weights s) p q hm hj ≤ optScore p q hm i s :=
  ⟨endpoint_le_entryScore h.updates p q hm hj, h.opt_ge j hj⟩

/-- The two comparisons on p. 49, without independence of a location and H. -/
theorem sandwich (j : ℤ) :
    boundaryScore p q m j (optColumn p q hm i s) s ≤
        entryScore p q m i j s - optScore p q hm i s ∧
    entryScore p q m i j s - optScore p q hm i s ≤
        boundaryScore p q m j (entryColumn m i s) s := by
  constructor
  · have he := h.entry_ge j (optColumn_ge p q hm i s)
    rw [← h.opt_eq] at he
    linarith only [he]
  · rw [h.entry_eq j]
    linarith only [h.opt_ge _ (entryColumn_ge m i s)]

theorem abs_difference_le (j : ℤ) :
    |optScore p q hm i s - entryScore p q m i j s| ≤
      max |boundaryScore p q m j (optColumn p q hm i s) s|
        |boundaryScore p q m j (entryColumn m i s) s| := by
  rw [abs_sub_comm]
  obtain ⟨hl, hu⟩ := h.sandwich j
  exact abs_le.mpr ⟨(neg_le_neg (le_max_left ..)).trans ((neg_abs_le _).trans hl),
    hu.trans ((le_abs_self _).trans (le_max_right ..))⟩

end Entrance

/-- A single event for all positive heights, all starting columns and all
reference columns. The final premise is exactly the direction conclusion
of the stationary increment theorem. -/
theorem ae_entrance (hμ : ConditionB μ) (hp : (∫ t, t ∂μ) < p)
    (hν : RecoveringLaw (iidLaw μ) ν)
    (hd : ∀ᵐ s ∂(ν : Measure State), ∀ γ, RecoveringPath s γ → ∀ z,
      AccumulationDirection γ z → 0 < z.2 ∧ ∃ ρ ∈ contacts μ p, z = z.2 • (ρ, (1 : ℝ))) :
    ∀ᵐ s ∂(ν : Measure State), ∀ (m : ℤ) (hm : 0 < m) (i : ℤ),
      Entrance p (price μ p) hm i s := by
  refine ae_all_iff.mpr fun m => ae_all_iff.mpr fun hm => ae_all_iff.mpr fun i => ?_
  filter_upwards [hν.localRule, hd, ae_optScore hμ hp hν hm i] with s hu hdir ho
  exact ⟨hu, recovering_reaches_row hu (fun γ hγ z hz => (hdir γ hγ z hz).1) m i,
    ho.1, ho.2⟩

end LPP.Directional
