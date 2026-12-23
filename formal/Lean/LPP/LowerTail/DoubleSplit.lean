module

public import LPP.Paths.Rows
public import LPP.Model.Weights
import Mathlib.Tactic.Linarith

/-!
# Splitting a row score and reversing the upper piece

Proved, pp. 39–40. The lower piece ends immediately before the first
entrance into the upper slab. Rotating the weights about the midpoint
between the origin and the final vertex lets us read the upper piece
backwards from the origin. This preserves its score and the product law.
-/

@[expose] public section
noncomputable section

open MeasureTheory

namespace LPP.LowerTail

variable {x y : Site} {m l : ℤ}

/-- A half-turn swapping the origin with the point `t`. -/
def halfTurn (t : Site) (ω : Site → ℝ) : Site → ℝ := fun x ↦ ω (t - x)

@[simp] theorem halfTurn_apply_sub (t : Site) (ω : Site → ℝ) (x : Site) :
    halfTurn t ω (t - x) = ω x := by
  simp [halfTurn]

theorem iid_halfTurn (μ : Measure ℝ) [IsProbabilityMeasure μ] (t : Site) :
    MeasurePreserving (halfTurn t) (iid μ) (iid μ) := by
  let e : Site ≃ Site := ⟨(t - ·), (t - ·), fun _ ↦ sub_sub_cancel _ _,
    fun _ ↦ sub_sub_cancel _ _⟩
  have he : halfTurn t = ⇑(MeasurableEquiv.piCongrLeft (fun _ : Site ↦ ℝ) e) := by
    funext ω x
    obtain ⟨y, rfl⟩ := e.surjective x
    rw [MeasurableEquiv.piCongrLeft_apply_apply]
    exact halfTurn_apply_sub t ω y
  refine ⟨by unfold halfTurn; fun_prop, ?_⟩
  rw [he]
  exact Measure.infinitePi_map_piCongrLeft (fun _ : Site ↦ μ) e

private theorem reverse_step (t : Site) (e : Step x y) : Step (t - y) (t - x) := by
  rcases e with rfl | rfl
  · left
    ext <;> simp only [east, Prod.fst_sub, Prod.snd_sub]
    omega
  · right
    ext <;> simp only [north, Prod.fst_sub, Prod.snd_sub]
    omega

theorem reverse_departure (t : Site) (ω : Site → ℝ) (a : Path x y) :
    ∃ b : Path (t - y) (t - x), b.departure (halfTurn t ω) = a.arrival ω := by
  induction a with
  | nil x => exact ⟨Path.nil _, rfl⟩
  | cons e a ih =>
    obtain ⟨b, hb⟩ := ih
    refine ⟨b.append (.cons (reverse_step t e) (.nil _)), ?_⟩
    simp [hb, add_comm]

theorem reverse_rowScore (t : Site) (ω : Site → ℝ) (p q : ℝ) (a : Path x y) :
    ∃ b : Path (t - y) (t - x), b.rowScore (halfTurn t ω) p q = a.rowScore ω p q := by
  obtain ⟨b, hb⟩ := reverse_departure t ω a
  refine ⟨b, ?_⟩
  simp only [Path.rowScore, hb, Path.arrival_eq_departure, halfTurn_apply_sub, Prod.fst_sub,
    Prod.snd_sub, Int.cast_sub]
  linarith

/-- Decompose a path at the step entering row `m`. -/
theorem split_first_entrance (a : Path x y) (hx : x.2 < m) (hy : m ≤ y.2) :
    ∃ r : Site, r.2 = m - 1 ∧ ∃ b : Path x r, ∃ c : Path (north r) y,
      a = b.extendNorth.append c := by
  induction a with
  | nil => omega
  | @cons x z y e a ih =>
    by_cases hz : z.2 < m
    · obtain ⟨r, hr, b, c, rfl⟩ := ih hz hy
      exact ⟨r, hr, .cons e b, c, rfl⟩
    rcases e with rfl | rfl
    · exact False.elim (hz hx)
    · change ¬ x.2 + 1 < m at hz
      exact ⟨x, by omega, .nil x, a, rfl⟩

private theorem endpoint_of_piece (ω : Site → ℝ) (p q : ℝ) (hm : 0 < m) (j : ℕ)
    (a : Path x y) (hx : x = 0) (hy : y = ((j : ℤ), m - 1)) :
    a.rowScore ω p q ≤ endpointValue ω p q hm (Int.natCast_nonneg j) := by
  subst x y
  exact a.rowScore_le ω p q

/-- The two slabs may have distinct positive heights. -/
theorem endpoint_split (ω : Site → ℝ) (p q : ℝ) (hm : 0 < m) (hl : 0 < l) (j : ℕ) :
    ∃ i k : ℕ, i + k = j ∧
      endpointValue ω p q (add_pos hm hl) (Int.natCast_nonneg j) ≤
        endpointValue ω p q hm (Int.natCast_nonneg i) +
        endpointValue (halfTurn (j, m + l - 1) ω) p q hl (Int.natCast_nonneg k) := by
  let t : Site := (j, m + l - 1)
  have ht : (0 : Site) ≤ t := ⟨Int.natCast_nonneg _, by change 0 ≤ m + l - 1; omega⟩
  obtain ⟨a, ha⟩ := exists_optimal_piece ω p q ht
  obtain ⟨r, hr, b, c, rfl⟩ := split_first_entrance a hm (by change m ≤ m + l - 1; omega)
  obtain ⟨d, hd⟩ := reverse_rowScore t ω p q c
  have h₁ : 0 ≤ r.1 := b.le.1
  have h₂ : r.1 ≤ (j : ℤ) := c.le.1
  let i := r.1.toNat
  let k := ((j : ℤ) - r.1).toNat
  refine ⟨i, k, by unfold i k; omega, ?_⟩
  have hb := endpoint_of_piece ω p q hm i b rfl (by ext <;> simp [i, h₁, hr])
  have hd' := endpoint_of_piece (halfTurn t ω) p q hl k d (sub_self _) (by
    ext <;> simp only [Prod.fst_sub, Prod.snd_sub, north, t, k] <;> omega)
  rw [hd] at hd'
  change rowValue ω p q ht ≤ _
  rw [← ha, Path.rowScore_append]
  exact add_le_add hb hd'

end LPP.LowerTail
