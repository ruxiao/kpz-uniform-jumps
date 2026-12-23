module

public import LPP.Stationary.Limit

/-!
# Recovery and the variational inequality on p. 35

Each legal step costs at most the cocycle increment. Taking the smaller of the
two increments produces a maximizing ray even at a tie.
-/

@[expose] public section
open MeasureTheory
namespace LPP.Stationary

variable {s : State} {x y z : Site}

/-- Every local increment dominates the departure weight. -/
theorem step_le (h : Update x s) (e : Step x y) :
    weights s x ≤ increment s x y := by
  rw [← recovery h]
  rcases e with rfl | rfl
  · exact min_le_left _ _
  · exact min_le_right _ _

theorem path_le_increment (h : ∀ v, Update v s) (p : Path x y) :
    p.departure (weights s) ≤ increment s x y := by
  induction p with
  | nil => simp [increment]
  | cons e p ih =>
    rw [Path.departure_cons]
    exact (add_le_add (step_le (h _) e) ih).trans_eq (increment_add s _ _ _)

theorem passage_le_increment (h : ∀ v, Update v s) (hxy : x ≤ y) :
    passage (weights s) hxy ≤ increment s x y := by
  obtain ⟨p, hp⟩ := exists_geodesic (weights s) hxy
  exact hp ▸ path_le_increment h p

theorem RecoveringLaw.dominates {π : ProbabilityMeasure Environment}
    {ν : ProbabilityMeasure State} (h : RecoveringLaw π ν) :
    ∀ᵐ t ∂(ν : Measure State), ∀ (x y : Site) (hxy : x ≤ y),
      passage (weights t) hxy ≤ increment t x y := by
  filter_upwards [h.localRule] with t ht using fun _ _ hxy => passage_le_increment ht hxy

noncomputable section

/-- A deterministic tie rule is used only to construct a ray. -/
def nextSite (s : State) (x : Site) :=
  if increment s x (east x) ≤ increment s x (north x) then east x else north x

theorem next_step (s : State) (x : Site) : Step x (nextSite s x) := by
  unfold nextSite
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem next_eq (h : Update x s) : increment s x (nextSite s x) = weights s x := by
  rw [← recovery h]
  unfold nextSite
  split
  · exact (min_eq_left ‹_›).symm
  · exact (min_eq_right (le_of_not_ge ‹_›)).symm

def ray (s : State) (x : Site) (n : ℕ) : Site := (nextSite s)^[n] x

theorem ray_step (s : State) (x : Site) (n : ℕ) :
    Step (ray s x n) (ray s x (n+1)) := by
  rw [ray, ray, Function.iterate_succ_apply']
  exact next_step _ _

/-- Every finite prefix has a maximizing path whose weight is exactly the increment. -/
theorem ray_prefix (h : ∀ v, Update v s) (x : Site) (n : ℕ) :
    ∃ p : Path x (ray s x n), p.departure (weights s) = increment s x (ray s x n) := by
  induction n generalizing x with
  | zero => exact ⟨Path.nil x, (sub_self _).symm⟩
  | succ n ih =>
    obtain ⟨p, hp⟩ := ih (nextSite s x)
    rw [show ray s x (n+1) = ray s (nextSite s x) n from Function.iterate_succ_apply _ _ _]
    refine ⟨Path.cons (next_step s x) p, ?_⟩
    rw [Path.departure_cons, hp, ← next_eq (h x), increment_add]

/-- The same equality holds on every subinterval along the ray. -/
theorem ray_segment (h : ∀ v, Update v s) (x : Site) (m n : ℕ) :
    ∃ hxy : ray s x m ≤ ray s x (n + m),
      passage (weights s) hxy = increment s (ray s x m) (ray s x (n + m)) := by
  have he : ray s x (n + m) = ray s (ray s x m) n := Function.iterate_add_apply _ _ _ _
  rw [he]
  obtain ⟨p, hp⟩ := ray_prefix h (ray s x m) n
  exact ⟨p.le, le_antisymm (passage_le_increment h p.le) (hp ▸ p.departure_le (weights s))⟩

end
end LPP.Stationary
