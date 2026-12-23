import JumpTiltBarrierAlgebra
import Mathlib.Order.Monotone.Basic

noncomputable section
namespace KpzJumpAudit

/-- Ordering of one-step spatial increments is sufficient for the
two-endpoint bound on an arbitrary anchored profile difference,
including sites to the left of the anchor. -/
theorem anchored_between_of_ordered_increments (Hlo H Hhi : ℤ→ℝ)
    (hlo : ∀ i,Hlo (i+1)-Hlo i≤H (i+1)-H i)
    (hhi : ∀ i,H (i+1)-H i≤Hhi (i+1)-Hhi i)
    (i j : ℤ) :
    min (Hlo i-Hlo j) (Hhi i-Hhi j)≤H i-H j ∧
      H i-H j≤max (Hlo i-Hlo j) (Hhi i-Hhi j) := by
  have M₁ : Monotone (fun i=>H i-Hlo i) :=
    monotone_int_of_le_succ fun k=>by have hh := hlo k;linarith
  have M₂ : Monotone (fun i=>Hhi i-H i) :=
    monotone_int_of_le_succ fun k=>by have hh := hhi k;linarith
  rcases le_total j i with h|h
  · have a := M₁ h
    have b := M₂ h
    change H j-Hlo j≤H i-Hlo i at a
    change Hhi j-H j≤Hhi i-H i at b
    exact ⟨(min_le_left _ _).trans (by linarith), (show H i-H j≤Hhi i-Hhi j by linarith).trans (le_max_right _ _)⟩
  · have a := M₁ h
    have b := M₂ h
    change H i-Hlo i≤H j-Hlo j at a
    change Hhi i-H i≤Hhi j-H j at b
    exact ⟨(min_le_right _ _).trans (by linarith), (show H i-H j≤Hlo i-Hlo j by linarith).trans (le_max_left _ _)⟩

/-- A single pair of endpoint fluctuation bounds implies a common
pointwise barrier valid for every intermediate tilt. -/
theorem tilt_common_anchor_barrier (d lo hi A W α ε z C : ℝ)
    (hA : 0<A) (hW : 0<W) (hε : 0≤ε) (hα : 0≤α)
    (Hlo H Hhi : ℤ→ℝ) (j : ℤ)
    (hl : |lo-d|≤ε*A/W) (hh : |hi-d|≤ε*A/W)
    (hlo : ∀ i,Hlo (i+1)-Hlo i≤H (i+1)-H i)
    (hhi : ∀ i,H (i+1)-H i≤Hhi (i+1)-Hhi i)
    (hbarlo : ∀ i,|Hlo i-Hlo j-lo*((i:ℝ)-j)|≤C*z*A+α*A/W*|(i:ℝ)-j|)
    (hbarhi : ∀ i,|Hhi i-Hhi j-hi*((i:ℝ)-j)|≤C*z*A+α*A/W*|(i:ℝ)-j|) :
    ∀ i,|H i-H j-d*((i:ℝ)-j)|≤C*z*A+(α+ε)*A/W*|(i:ℝ)-j| := by
  intro i
  have B := ordered_tilt_center_bound d lo hi ((i:ℝ)-j) (Hlo i-Hlo j) (Hhi i-Hhi j) (H i-H j)
    (ε*A/W) (by positivity) hl hh (anchored_between_of_ordered_increments Hlo H Hhi hlo hhi i j)
  have Hmax := max_le (hbarlo i) (hbarhi i)
  exact B.trans ((add_le_add_right Hmax _).trans_eq (by ring))

#print axioms anchored_between_of_ordered_increments
#print axioms tilt_common_anchor_barrier
end KpzJumpAudit
