module

public import LPP.Stationary.ProfileTest
import Mathlib.Tactic.Linarith

/-!
# Decomposition at the end of the first row, p. 35

Proved. Split an optimal path just before its first north step. The final
weight of the horizontal segment is at most one. The remaining sum is
bounded by the profile in the preceding row, including at time zero.
-/

@[expose] public section
noncomputable section

open MeasureTheory

namespace LPP.Stationary.VerticalTail

variable {p q : ℝ} {ω : Environment} {x y : Site}

private theorem first_row (ho : Optimal p q ω) (a : Path x y) (hy : y.2 = -1) :
    ∃ z : Site, z.2 = x.2 ∧ ∃ h : x ≤ z,
      a.departure ω + ω y - p * y.1 ≤ passage ω h + ω z + profile p q ω (north z) := by
  induction a with
  | nil x =>
    refine ⟨x,rfl,le_rfl,?_⟩
    rw [profile_boundary _ _ _ (by simp [north, hy]), passage_self, Path.departure_nil]
    simp [north, sub_eq_add_neg]
  | @cons x v y e a ih =>
    simp only [Path.departure_cons]
    rcases e with rfl | rfl
    · obtain ⟨z,hz,h,ha⟩ := ih hy
      have he : Step x (east x) := Or.inl rfl
      have hstep : ω x ≤ passage ω he.le := by
        simpa using (Path.cons he (.nil _)).departure_le ω
      refine ⟨z,hz,he.le.trans h,?_⟩
      linarith only [ha, hstep, passage_superadditive ω he.le h]
    · refine ⟨x,rfl,le_rfl,?_⟩
      have hv : (north x).2 < 0 := by have := a.le.2; omega
      have ha := (ho _ hv).1 y hy a.le
      rw [payoff] at ha
      rw [passage_self]
      linarith only [ha,a.departure_le ω]

def rowEnd (n k : ℕ) : Site := ((k : ℤ), -((n + 1 : ℕ) : ℤ))

theorem row_le (n k : ℕ) : timeSite (n+1) ≤ rowEnd n k := ⟨Int.natCast_nonneg _,le_rfl⟩

/-- The horizontal sum excludes the last vertex. -/
def rowPassage (n k : ℕ) (ω : Environment) : ℝ := passage ω (row_le n k)

/-- Proved. The event of a large vertical increment is covered by the two
events used on p. 35. The parameter `r` will be the intermediate price. -/
theorem split (ho : Optimal p q ω) (hw : ∀ y, ω y ∈ Set.Icc (0 : ℝ) 1)
    (n : ℕ) (r z : ℝ)
    (hv : 1 + z < profile p q ω (timeSite (n+1)) - profile p q ω (timeSite n)) :
    ∃ k : ℕ,
      horizontalInput k (sample p q n ω) ≤ (p+1)*k - ((p-r)*k + z/2) ∨
      r*k + z/2 < rowPassage n k ω := by
  obtain ⟨y,hy,h,he⟩ := (ho (timeSite (n+1)) (by simp [timeSite]; omega)).2
  obtain ⟨a,ha⟩ := exists_geodesic ω h
  obtain ⟨w,hwrow,hle,hbound⟩ := first_row ho a hy
  let k := w.1.toNat
  have ew : w = rowEnd n k := by
    refine Prod.ext ?_ hwrow
    exact (Int.toNat_of_nonneg (show 0 ≤ w.1 from hle.1)).symm
  have hpass : passage ω hle = rowPassage n k ω := by
    unfold rowPassage
    congr 1
  have hn : north w = ((k : ℤ), -(n : ℤ)) := by
    rw [ew]
    ext <;> simp [north,rowEnd]
  rw [hn, hpass,ha] at hbound
  rw [he,payoff] at hv
  refine ⟨k,?_⟩
  rw [horizontalInput_sample]
  by_cases hu : r * k + z/2 < rowPassage n k ω
  · exact Or.inr hu
  · exact Or.inl (by linarith only [hbound,hv, (hw w).2,not_lt.mp hu])

end LPP.Stationary.VerticalTail
