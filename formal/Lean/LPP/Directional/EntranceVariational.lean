module

public import LPP.Directional.EntranceRay
import Mathlib.Tactic.Linarith

/-!
# Variational representation by the recovering path, (4.4) on p. 48

Before the last north step the departure sum equals the passage value.
The last step recovers the terminal weight, which is included in the row score.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace LPP.Directional

open Stationary

variable {m i y : ℤ} {s : State}

private theorem rowValue_formula (s : State) (p q : ℝ) (hm : 0 < m) (hy : i ≤ y)
    (h : ((i,0) : Site) ≤ (y,m-1)) :
    endpointValue (weights s) p q hm hy =
      (passage (weights s) h + weights s (y,m-1)) - (p * (y-i : ℤ) + q*m) := by
  simp only [endpointValue, rowValue, Int.cast_zero, Int.cast_sub, Int.cast_one]
  linarith

theorem endpoint_le_centered (hu : ∀ v, Update v s) (p q : ℝ) (hm : 0 < m) (hy : i ≤ y) :
    endpointValue (weights s) p q hm hy ≤ centered p q (i,0) (y,m) s := by
  have h : ((i,0) : Site) ≤ (y,m-1) := ⟨hy, by dsimp; omega⟩
  have he : Step (y,m-1) (y,m) := Or.inr (by simp [north])
  have hl := (add_le_add (passage_le_increment hu h) (step_le (hu _) he)).trans_eq
    (increment_add s _ _ _)
  rw [rowValue_formula s p q hm hy h, centered]
  simp only [Prod.fst_sub, Prod.snd_sub, sub_zero]
  exact sub_le_sub hl le_rfl

/-- At the first entrance column the lower bound is sharp. -/
theorem endpoint_entry_eq (hu : ∀ v, Update v s) (p q : ℝ) (hm : 0 < m)
    (h : ∃ n, m ≤ (ray s (i,0) n).2) :
    endpointValue (weights s) p q hm (entryColumn_ge m i s) =
      centered p q (i,0) (entryColumn m i s,m) s := by
  obtain ⟨n, -, hb, ht, -⟩ := entry_last_step hm h
  have hr := ray_segment hu (i,0) 0 n
  rw [Nat.add_zero, hb] at hr
  change ∃ hxy : ((i,0) : Site) ≤ (entryColumn m i s,m-1),
    passage (weights s) hxy = increment s (i,0) (entryColumn m i s,m-1) at hr
  obtain ⟨hxy, hp⟩ := hr
  have he := (recovering_ray hu (i,0) n).2
  rw [hb, ht] at he
  rw [rowValue_formula _ _ _ _ _ hxy, hp, ← he, increment_add, centered]
  simp

theorem endpoint_add_boundary_le (hu : ∀ v, Update v s) (p q : ℝ) (hm : 0 < m)
    (j : ℤ) (hy : i ≤ y) :
    endpointValue (weights s) p q hm hy + boundaryScore p q m j y s ≤
      entryScore p q m i j s :=
  (add_le_add (endpoint_le_centered hu p q hm hy) le_rfl).trans_eq
    (centered_add p q s (i,0) (y,m) (j,m))

theorem entryScore_eq (hu : ∀ v, Update v s) (p q : ℝ) (hm : 0 < m)
    (j : ℤ) (h : ∃ n, m ≤ (ray s (i,0) n).2) :
    entryScore p q m i j s =
      endpointValue (weights s) p q hm (entryColumn_ge m i s) +
        boundaryScore p q m j (entryColumn m i s) s := by
  rw [endpoint_entry_eq hu p q hm h]
  exact (centered_add p q s (i,0) (entryColumn m i s,m) (j,m)).symm

/-- Formula (4.4), including attainment of the maximum. -/
theorem entryScore_isGreatest (hu : ∀ v, Update v s) (p q : ℝ) (hm : 0 < m)
    (j : ℤ) (h : ∃ n, m ≤ (ray s (i,0) n).2) :
    IsGreatest (range (fun y : Ici i =>
      endpointValue (weights s) p q hm y.property + boundaryScore p q m j y.val s))
      (entryScore p q m i j s) := by
  refine ⟨⟨⟨entryColumn m i s, entryColumn_ge m i s⟩, (entryScore_eq hu p q hm j h).symm⟩, ?_⟩
  rintro _ ⟨y, rfl⟩
  exact endpoint_add_boundary_le hu p q hm j y.property

theorem entryScore_eq_sup (hu : ∀ v, Update v s) (p q : ℝ) (hm : 0 < m)
    (j : ℤ) (h : ∃ n, m ≤ (ray s (i,0) n).2) :
    entryScore p q m i j s = ⨆ y : Ici i,
      endpointValue (weights s) p q hm y.property + boundaryScore p q m j y.val s :=
  (entryScore_isGreatest hu p q hm j h).csSup_eq.symm

theorem endpoint_le_entryScore (hu : ∀ v, Update v s) (p q : ℝ) (hm : 0 < m)
    (hy : i ≤ y) :
    endpointValue (weights s) p q hm hy ≤ entryScore p q m i y s :=
  endpoint_le_centered hu p q hm hy

end LPP.Directional
