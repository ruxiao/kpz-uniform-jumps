import JumpTiltTraceOrder
import Mathlib.Algebra.Order.BigOperators.Group.Finset

noncomputable section
open Classical LPP.Profile
namespace KpzJumpAudit

/-- Two deterministic test terminals suffice for every intermediate
tilt and arbitrary other terminal: if their paths avoid the moving
window on the two respective sides then all visiting paths have
terminal between the tests. -/
theorem visitor_terminal_between (F G J : ℤ→Row)
    (hFG : ∀ t x,F t x-F t (x-1)≤G t x-G t (x-1))
    (hGJ : ∀ t x,G t x-G t (x-1)≤J t x-J t (x-1))
    (n : ℕ) (t x ylo yhi : ℤ) (v L U : ℝ)
    (hlo : ∀ k≤n,(backTrace J k t ylo:ℝ)-v*((t:ℝ)-k)<L)
    (hhi : ∀ k≤n,U<(backTrace F k t yhi:ℝ)-v*((t:ℝ)-k))
    (hvisit : ∃ k≤n,L≤(backTrace G k t x:ℝ)-v*((t:ℝ)-k) ∧
        (backTrace G k t x:ℝ)-v*((t:ℝ)-k)≤U) :
    ylo<x ∧ x<yhi := by
  obtain ⟨k,hk,hL,hU⟩ := hvisit
  constructor
  · by_contra! H
    have h₁ := backTrace_tilt_order G J hGJ k t x
    have h₂ := backTrace_terminal_mono J k t H
    have h₃ : (backTrace G k t x:ℝ)≤backTrace J k t ylo := by exact_mod_cast h₁.trans h₂
    linarith [hlo k hk]
  · by_contra! H
    have h₁ := backTrace_tilt_order F G hFG k t yhi
    have h₂ := backTrace_terminal_mono G k t H
    have h₃ : (backTrace F k t yhi:ℝ)≤backTrace G k t x := by exact_mod_cast h₁.trans h₂
    linarith [hhi k hk]

/-- A diameter bound relative to the test terminal implies the required
one-sided avoidance whenever the test is far enough away. -/
theorem test_terminal_avoidance (F : ℤ→Row) (n : ℕ) (t y : ℤ) (v L U R : ℝ)
    (hdiam : ∀ k≤n,|(backTrace F k t y:ℝ)-v*((t:ℝ)-k)-((y:ℝ)-v*t)|≤R) :
    ((y:ℝ)-v*t+R<L→∀ k≤n,(backTrace F k t y:ℝ)-v*((t:ℝ)-k)<L) ∧
      (U<(y:ℝ)-v*t-R→∀ k≤n,U<(backTrace F k t y:ℝ)-v*((t:ℝ)-k)) := by
  constructor
  · intro h k hk
    linarith [(abs_le.mp (hdiam k hk)).2]
  · intro h k hk
    linarith [(abs_le.mp (hdiam k hk)).1]

#print axioms visitor_terminal_between
#print axioms test_terminal_avoidance
end KpzJumpAudit
