module

public import LPP.Profile.AncestorMax
public import LPP.Profile.Basic

/-!
# Modified input and two maximizing ancestors, (4.5)

At age s we read the pinned row at -s-1, the weight row at -s, and then
s ordinary updates. We also allow a lift on the sites strictly to the left
of x. Removing a nonnegative lift keeps both marked ancestors, p. 54.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace LPP.Profile
open Stationary

def base (h : Row) (k : ℤ) : ℝ := max (h (k-1)) (h k)

/-- With lift a = 0 this is exactly (4.5). -/
def marked (h w : Row) (x : ℤ) (a u v : ℝ) : Row := fun k =>
  if k < x then base h (k+1) + w k + a
  else if k = x then base h (x+1) + u
  else if k = x+1 then base h (x+1) + v
  else base h k + w k

@[simp] theorem marked_left (h w : Row) (x : ℤ) (a u v : ℝ) :
    marked h w x a u v x = base h (x+1) + u := by simp [marked]

@[simp] theorem marked_right (h w : Row) (x : ℤ) (a u v : ℝ) :
    marked h w x a u v (x+1) = base h (x+1) + v := by simp [marked]

/-- The row used at step n, with n starting at zero. Only n < s matter. -/
def later (s : ℕ) (σ : State) (n : ℕ) : Row := W (-(s:ℤ)+n+1) σ

def modified (s : ℕ) (x : ℤ) (a u v : ℝ) (σ : State) : Row :=
  marked (pinned (-(s:ℤ)-1) σ) (W (-(s:ℤ)) σ) x a u v

def markedOutput (s : ℕ) (x : ℤ) (a u v : ℝ) (σ : State) : Row :=
  Qs (later s σ) s (modified s x a u v σ)

def markedAncestor (s : ℕ) (x i : ℤ) (a u v : ℝ) (σ : State) : ℤ :=
  ancestor (later s σ) s (modified s x a u v σ) i

def MarkedPair (s : ℕ) (x i j : ℤ) (a u v : ℝ) (σ : State) : Prop :=
  markedAncestor s x i a u v σ = x ∧ markedAncestor s x j a u v σ = x+1

@[simp] theorem markedPair_zero (x i j : ℤ) (a u v : ℝ) (σ : State) :
    MarkedPair 0 x i j a u v σ ↔ i = x ∧ j = x+1 := Iff.rfl

variable {s : ℕ} {x i j : ℤ} {a u v : ℝ} {σ : State}

theorem MarkedPair.range (h : MarkedPair s x i j a u v σ) :
    x ∈ Icc (i-s) i ∧ x+1 ∈ Icc (j-s) j := by
  have hi := ancestor_mem (later s σ) s (modified s x a u v σ) i
  have hj := ancestor_mem (later s σ) s (modified s x a u v σ) j
  unfold MarkedPair markedAncestor at h
  rw [h.1] at hi
  rw [h.2] at hj
  exact ⟨hi,hj⟩

theorem MarkedPair.dist (h : MarkedPair s x i j a u v σ) : i < j ∧ j-i ≤ s+1 := by
  have hm := ancestor_mono (later s σ) s (modified s x a u v σ)
  refine ⟨lt_of_not_ge fun hij => ?_,?_⟩
  · have he := hm hij
    change markedAncestor s x j a u v σ ≤ markedAncestor s x i a u v σ at he
    rw [h.2, h.1] at he
    omega
  · obtain ⟨⟨_,_⟩,⟨_,_⟩⟩ := h.range
    omega

/-- Removing a nonnegative lift on the competitors preserves the marked
ancestors in the boosted experiment of p. 54. -/
theorem MarkedPair.lower (h : MarkedPair s x i j a u v σ) (ha : 0 ≤ a) :
    MarkedPair s x i j 0 u v σ := by
  have hl : modified s x 0 u v σ ≤ modified s x a u v σ := by
    intro k
    by_cases hk : k < x
    · simp only [modified, marked, hk, ↓reduceIte, add_zero]
      exact le_add_of_nonneg_right ha
    · simp only [modified, marked, hk, ↓reduceIte, le_refl]
  unfold MarkedPair markedAncestor at h ⊢
  constructor
  · exact (ancestor_of_lower (w := later s σ) (s := s) (i := i) hl
      (by rw [h.1]; simp [modified])).2.trans h.1
  · exact (ancestor_of_lower (w := later s σ) (s := s) (i := j) hl
      (by rw [h.2]; simp [modified])).2.trans h.2

end LPP.Profile
