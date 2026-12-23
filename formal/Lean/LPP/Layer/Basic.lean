module

public import LPP.LowerTail.MarkTerminalVisit
public import LPP.Paths.Rows
import Mathlib.Tactic.Ring

/-! # Moving layer coordinates and the diameter of a path, p. 87 -/

@[expose] public section
noncomputable section

namespace LPP.Layer

/-- Station coordinate in the moving frame with intercept c and scale W. -/
def x (v c W : ℝ) (z : Site) : ℝ := ((z.1:ℝ) - v*layer z - c) / W

variable {a b u w : Site}

def pairs (π : Path a b) : Finset (Site × Site) :=
  (insert b π.departureSites) ×ˢ (insert b π.departureSites)

theorem mem_pairs (π : Path a b) :
    (u,w) ∈ pairs π ↔ π.Visits u ∧ π.Visits w := by
  rw [pairs, Finset.mem_product, π.visits_iff_mem_insert, π.visits_iff_mem_insert]

theorem pairs_nonempty (π : Path a b) : (pairs π).Nonempty :=
  ⟨(a,a),(mem_pairs π).mpr ⟨π.visits_start,π.visits_start⟩⟩

/-- Diameter in the moving frame, including both endpoints. -/
def diam (v W : ℝ) (π : Path a b) : ℝ :=
  (pairs π).sup' (pairs_nonempty π) fun z => |x v 0 W z.1 - x v 0 W z.2|

theorem x_sub_x (v c c' W : ℝ) (u w : Site) :
    x v c W u - x v c W w = x v c' W u - x v c' W w := by
  unfold x
  ring

theorem abs_sub_le_diam (v c W : ℝ) (π : Path a b) (hu : π.Visits u) (hw : π.Visits w) :
    |x v c W u - x v c W w| ≤ diam v W π := by
  rw [x_sub_x v c 0 W]
  exact Finset.le_sup' (fun z : Site × Site => |x v 0 W z.1 - x v 0 W z.2|)
    ((mem_pairs π).mpr ⟨hu,hw⟩)

theorem diam_le (v c W : ℝ) (π : Path a b) {D : ℝ}
    (h : ∀ u, π.Visits u → ∀ w, π.Visits w → |x v c W u - x v c W w| ≤ D) :
    diam v W π ≤ D := by
  apply Finset.sup'_le
  rintro ⟨u,w⟩ hw
  obtain ⟨hu,hw⟩ := (mem_pairs π).mp hw
  change |x v 0 W u - x v 0 W w| ≤ D
  rw [← x_sub_x v c 0 W]
  exact h u hu w hw

theorem diam_attained (v c W : ℝ) (π : Path a b) :
    ∃ u, π.Visits u ∧ ∃ w, π.Visits w ∧ diam v W π = |x v c W u - x v c W w| := by
  obtain ⟨⟨u,w⟩,h,he⟩ := Finset.exists_mem_eq_sup' (pairs_nonempty π)
    (fun z => |x v 0 W z.1 - x v 0 W z.2|)
  obtain ⟨hu,hw⟩ := (mem_pairs π).mp h
  exact ⟨u,hu,w,hw,he.trans (congrArg abs (x_sub_x v 0 c W u w))⟩

theorem diam_nonneg (v W : ℝ) (π : Path a b) : 0 ≤ diam v W π :=
  (abs_nonneg _).trans (abs_sub_le_diam v 0 W π π.visits_start π.visits_end)

end LPP.Layer
