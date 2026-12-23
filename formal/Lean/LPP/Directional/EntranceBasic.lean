module

public import LPP.Shape.UniformStationary
public import LPP.Stationary.ProfileLaw
public import LPP.LowerTail.ShortMedian
import Mathlib.Tactic.Ring

/-!
# The recovering entrance and the free optimum, notation for pp. 48–49

The reference column j is arbitrary. For (4.4) and its consequences it may
be taken to be the minimizing displacement at height m. The ray uses the
east edge in a tie.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace LPP.Directional

open Stationary LowerTail

/-- The centered increment S. -/
def centered (p q : ℝ) (x y : Site) (s : State) : ℝ :=
  increment s x y - (p * (y-x).1 + q * (y-x).2)

/-- The centered increment Fᵢ from row zero to the reference point. -/
def entryScore (p q : ℝ) (m i j : ℤ) (s : State) : ℝ := centered p q (i,0) (j,m) s

/-- The upper horizontal increment H(y). -/
def boundaryScore (p q : ℝ) (m j y : ℤ) (s : State) : ℝ := centered p q (y,m) (j,m) s

/-- First time the recovering ray reaches or passes the target height.
The default on the exceptional set is zero. -/
def entryTime (m i : ℤ) (s : State) : ℕ :=
  firstWitness fun n => m ≤ (ray s (i,0) n).2

/-- The first entrance column Kᵢ of the recovering path. -/
def entryColumn (m i : ℤ) (s : State) : ℤ :=
  (ray s (i,0) (entryTime m i s)).1

/-- The absolute terminal column Jᵢ of the free optimum. -/
def optColumn {m : ℤ} (p q : ℝ) (hm : 0 < m) (i : ℤ) (s : State) : ℤ :=
  i + (freeTerminal p q hm (translate (i,0) (weights s)) : ℤ)

/-- The free score Uᵢ at height m. -/
def optScore {m : ℤ} (p q : ℝ) (hm : 0 < m) (i : ℤ) (s : State) : ℝ :=
  freeScore p q hm (translate (i,0) (weights s))

theorem centered_add (p q : ℝ) (s : State) (x y z : Site) :
    centered p q x y s + centered p q y z s = centered p q x z s := by
  simp only [centered, increment, Prod.fst_sub, Prod.snd_sub, Int.cast_sub]
  ring

theorem centered_shift (p q : ℝ) (a : Site) (s : State) (x y : Site) :
    centered p q x y (shift a s) = centered p q (x+a) (y+a) s := by
  simp [centered, shift_increment]

@[simp] theorem centered_self (p q : ℝ) (x : Site) (s : State) :
    centered p q x x s = 0 := by simp [centered, increment]

theorem centered_swap (p q : ℝ) (s : State) (x y : Site) :
    centered p q y x s = -centered p q x y s :=
  eq_neg_of_add_eq_zero_left ((centered_add p q s y x y).trans (centered_self p q y s))

theorem measurable_centered (p q : ℝ) (x y : Site) : Measurable (centered p q x y) := by
  unfold centered increment height
  fun_prop

theorem measurable_entryScore (p q : ℝ) (m i j : ℤ) : Measurable (entryScore p q m i j) :=
  measurable_centered p q _ _

theorem measurable_boundaryScore (p q : ℝ) (m j y : ℤ) : Measurable (boundaryScore p q m j y) :=
  measurable_centered p q _ _

theorem measurable_boundaryScore_comp (p q : ℝ) (m j : ℤ)
    {Y : State → ℤ} (hY : Measurable Y) :
    Measurable (fun s => boundaryScore p q m j (Y s) s) := by
  have he : Measurable (fun z : State × ℤ => boundaryScore p q m j z.2 z.1) :=
    measurable_from_prod_countable_left (measurable_boundaryScore p q m j)
  exact he.comp (measurable_id.prodMk hY)

private theorem measurable_translated_weights (i : ℤ) :
    Measurable fun s => translate (i,0) (weights s) :=
  Measurable.of_eval fun v => (measurable_pi_apply (v + (i,0))).comp continuous_weights.measurable

theorem measurable_optColumn {m : ℤ} (p q : ℝ) (hm : 0 < m) (i : ℤ) :
    Measurable (optColumn p q hm i) :=
  (measurable_of_countable fun k : ℕ => i + (k : ℤ)).comp
    ((measurable_freeTerminal p q hm).comp (measurable_translated_weights i))

theorem measurable_optScore {m : ℤ} (p q : ℝ) (hm : 0 < m) (i : ℤ) :
    Measurable (optScore p q hm i) :=
  (measurable_freeScore p q hm).comp (measurable_translated_weights i)

@[simp] theorem boundaryScore_self (p q : ℝ) (m j : ℤ) (s : State) :
    boundaryScore p q m j j s = 0 := centered_self p q _ s

theorem optColumn_ge {m : ℤ} (p q : ℝ) (hm : 0 < m) (i : ℤ) (s : State) :
    i ≤ optColumn p q hm i s := le_add_of_nonneg_right (Int.natCast_nonneg _)

end LPP.Directional
