import JumpAgeWindow

noncomputable section
open Classical MeasureTheory Set LPP.Stationary LPP.Profile LPP.Landscape
namespace KpzJumpAudit.FiniteLPP

/-- A birth at age k is exactly the first disagreement of the two
backward traces after k common steps. -/
theorem tube_label_trace (F G : ℤ → Row) (k : ℕ) (t x : ℤ) :
    (pairLabel F G (t - (↑(k+1:ℕ):ℤ)) (k+1) x).1 = 1 ↔
      (∀ j ≤ k, backTrace F j t x = backTrace G j t x) ∧
        backTrace F (k+1) t x ≠ backTrace G (k+1) t x := by
  let base := t - (↑(k+1:ℕ):ℤ)
  have h (y : ℤ) := pairLabel_trace F G base (k+1) 1 (by omega) (by omega) x y
  have ht : base + (↑(k+1:ℕ):ℤ) = t := by unfold base; omega
  have hb : base + (↑(1:ℕ):ℤ) = t-k := by unfold base; omega
  simp only [Nat.add_sub_cancel, ht, hb] at h
  constructor
  · intro hl
    let y := (pairLabel F G base (k+1) x).2
    obtain ⟨hc, hy, hs⟩ := (h y).mp (Prod.ext hl rfl)
    refine ⟨hc, ?_⟩
    rw [backTrace_succ_last, backTrace_succ_last, ← hc k le_rfl, hy]
    exact hs
  · rintro ⟨hc, hs⟩
    rw [backTrace_succ_last, backTrace_succ_last, ← hc k le_rfl] at hs
    exact congrArg Prod.fst ((h (backTrace F k t x)).mpr ⟨hc, rfl, hs⟩)

theorem tube_label_cut (F G : ℤ → Row) (k h : ℕ) (hh : h ≤ k)
    (hc : ∀ j ≤ k, backTrace F j 0 0 = backTrace G j 0 0)
    (hs : backTrace F (k+1) 0 0 ≠ backTrace G (k+1) 0 0) :
    (pairLabel F G (- (h:ℤ) - (↑(k-h+1:ℕ):ℤ)) (k-h+1) (backTrace F h 0 0)).1 = 1 := by
  rw [tube_label_trace]
  constructor
  · intro j hj
    have H := hc (h+j) (by omega)
    rw [backTrace_add F, backTrace_add G, zero_sub, ← hc h hh] at H
    exact H
  · rw [show k+1 = h+(k-h+1) by omega, backTrace_add F, backTrace_add G, zero_sub,
      ← hc h hh] at hs
    exact hs

/-- Along an optimizer for the first row the difference of the two
profiles cannot decrease as time runs forward. -/
private theorem tube_step (w F G : Row) (x : ℤ) :
    G (rowParent F x) - F (rowParent F x) ≤ update w G x - update w F x := by
  unfold rowParent update
  split
  · rename_i h
    rw [max_eq_right h.le]
    linarith [le_max_right (G (x-1)) (G x)]
  · rename_i h
    rw [max_eq_left (le_of_not_gt h)]
    linarith [le_max_left (G (x-1)) (G x)]

theorem tube_trace_difference (F G w : ℤ → Row)
    (hF : ∀ t, F t = update (w t) (F (t-1)))
    (hG : ∀ t, G t = update (w t) (G (t-1)))
    (h : ℕ) (t x : ℤ) :
    G (t-h) (backTrace F h t x) - F (t-h) (backTrace F h t x) ≤ G t x - F t x := by
  induction h generalizing t x with
  | zero => simp [backTrace]
  | succ h ih =>
    rw [backTrace, show t-↑(h+1:ℕ) = t-1-(h:ℤ) by omega]
    apply (ih (t-1) (rowParent (F (t-1)) x)).trans
    have H := tube_step (w t) (F (t-1)) (G (t-1)) x
    rw [← hG t, ← hF t] at H
    exact H

/-- Search leftwards from the end of a positive label. If the edge
has no strict increment, geometry forces its left neighbor to carry
the very same label. -/
theorem tube_label_start (A : ℤ → ℕ × ℤ) (Z : ℤ → ℝ)
    (hgeom : ∀ x, A (x-1) ≠ A x ∧ 0 < (A x).1 → Z (x-1) < Z x)
    (u y : ℤ) (huy : u ≤ y) (hlt : Z u < Z y) (hl : (A y).1 = 1) :
    ∃ x ∈ Ioc u y, Z (x-1) < Z x ∧ (A x).1 = 1 := by
  suffices ∀ n : ℕ, y-u ≤ n → ∃ x ∈ Ioc u y, Z (x-1) < Z x ∧ (A x).1 = 1 from
    this (y-u).toNat (by omega)
  intro n
  induction n generalizing y with
  | zero =>
    intro h
    exact False.elim (hlt.ne (congrArg Z (by omega)))
  | succ n ih =>
    intro h
    have hu : u < y := huy.lt_of_ne (fun he => hlt.ne (congrArg Z he))
    by_cases hy : Z (y-1) < Z y
    · exact ⟨y, ⟨hu, le_rfl⟩, hy, hl⟩
    have he : A (y-1) = A y := by
      by_contra hne
      exact hy (hgeom y ⟨hne, by omega⟩)
    obtain ⟨x, hx, hx'⟩ := ih (y-1) (by omega) (hlt.trans_le (le_of_not_gt hy))
      (by rw [he, hl]) (by omega)
    exact ⟨x, ⟨hx.1, hx.2.trans (by omega)⟩, hx'⟩

#print axioms tube_label_trace
#print axioms tube_label_cut
#print axioms tube_trace_difference
#print axioms tube_label_start
end KpzJumpAudit.FiniteLPP
