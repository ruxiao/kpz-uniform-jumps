module

public import LPP.Tube.Geometry

/-!
# Deterministic crossing families, pp. 46–47

The signs alone determine the list of test families and the center for the
remainder. A bit represents the choice of the positive or negative exit.
-/

@[expose] public section
noncomputable section
open Set

namespace LPP.Tube

/-- Pieces eligible for the crossing maximum J. -/
def crossings (m : ℤ) (ν γ D : ℝ) (w : ℕ) (C₀ σ : ℝ) : Set Piece :=
  {a | a ∈ pieces (tube m ν γ (3*D) w) ∧
    |(a.start.1 : ℝ) - ν * a.start.2 - γ| ≤ C₀*w ∧
    |(a.finish.1 : ℝ) - ν * a.finish.2 - (γ + σ*D*w)| ≤ C₀*w}

theorem crossings_finite (m : ℤ) (ν γ D : ℝ) (w : ℕ) (C₀ σ : ℝ) :
    (crossings m ν γ D w C₀ σ).Finite :=
  (pieces_finite (tube_finite m ν γ (3*D) w)).subset fun _ ha => ha.1

def sign (s : Bool) : ℝ := if s then 1 else -1

theorem sign_cases (s : Bool) : sign s = -1 ∨ sign s = 1 := by
  cases s <;> simp [sign]

@[simp] theorem abs_sign (s : Bool) : |sign s| = 1 := by
  cases s <;> simp [sign]

/-- Reading the signs in order gives the successive centers and crossings. -/
def crossingList (m : ℤ) (ν D : ℝ) (w : ℕ) (C₀ γ : ℝ) : List Bool → List (Set Piece)
  | [] => []
  | s :: ss => crossings m ν γ D w C₀ (sign s) ::
      crossingList m ν D w C₀ (γ + sign s * D * w) ss

@[simp] theorem length_crossingList (m : ℤ) (ν D : ℝ) (w : ℕ) (C₀ γ : ℝ) (ss : List Bool) :
    (crossingList m ν D w C₀ γ ss).length = ss.length := by
  induction ss generalizing γ with
  | nil => rfl
  | cons s ss ih => simp [crossingList, ih]

/-- Center after all completed exits. -/
def lastCenter (D : ℝ) (w : ℕ) (γ : ℝ) : List Bool → ℝ
  | [] => γ
  | s :: ss => lastCenter D w (γ + sign s * D * w) ss

end LPP.Tube
