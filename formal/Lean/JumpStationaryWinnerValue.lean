import JumpWinnerOptimal
import JumpStationaryTerminalDet

noncomputable section
open Classical MeasureTheory Set LPP.Stationary LPP.Directional
namespace KpzJumpAudit.FiniteLPP

def pinnedStationaryInput (p q : ℝ) (i : ℕ) (s : State) (x : ℕ) : ℝ :=
  centered p q (reflectedAt 0 x) (reflectedAt 0 i) s

theorem reflectedAt_north (t x : ℕ) :
    LPP.north (reflectedAt (t+1) x)=reflectedAt t x := by
  apply Prod.ext <;> simp [LPP.north,reflectedAt] <;> ring

theorem reflectedAt_east (t x : ℕ) (hx : 0<x) :
    LPP.east (reflectedAt (t+1) x)=reflectedAt t (x-1) := by
  apply Prod.ext <;> simp [LPP.east,reflectedAt,Nat.cast_sub (by omega : 1≤x)] <;> ring

/-- The stationary cocycle is an exact centered Bellman solution at
every interior spatial site. In the reflected arrival model the
centered price of the other predecessor differs by p−q. -/
theorem stationary_centered_recurrence (p q : ℝ) (s : State) (x y : LPP.Site)
    (h : Update x s) :
    centered p q x y s =
      max (centered p q (LPP.north x) y s)
        (centered p q (LPP.east x) y s-(p-q))+weights s x-q := by
  have hn := centered_add p q s x (LPP.north x) y
  have he := centered_add p q s x (LPP.east x) y
  have hN : centered p q x (LPP.north x) s = increment s x (LPP.north x)-q := by
    simp [centered,LPP.north]
  have hE : centered p q x (LPP.east x) s = increment s x (LPP.east x)-p := by
    simp [centered,LPP.east]
  rw [hN] at hn
  rw [hE] at he
  have hr := recovery h
  rcases le_total (increment s x (LPP.north x)) (increment s x (LPP.east x)) with hle|hle
  · rw [min_eq_right hle] at hr
    have hc : centered p q (LPP.east x) y s-(p-q)≤centered p q (LPP.north x) y s := by linarith only [hn,he,hle]
    rw [max_eq_left hc]
    linarith only [hn,hr]
  · rw [min_eq_left hle] at hr
    have hc : centered p q (LPP.north x) y s≤centered p q (LPP.east x) y s-(p-q) := by linarith only [hn,he,hle]
    rw [max_eq_right hc]
    linarith only [he,hr]

/-- The actual finite optimal value using the pinned stationary input
equals the cocycle's centered output at all terminals in the full
backward cone. There is no independent-weight surrogate. -/
theorem stationary_layer_value (N n x i : ℕ) (hn : n≤N) (hx : n≤x) (hxN : x≤N)
    (p q : ℝ) (s : State) (h : ∀ x,Update x s) :
    layerValue (pinnedStationaryInput p q i s) (rectWeight (fromStationary N s)) q (p-q) n x=
      centered p q (reflectedAt n x) (reflectedAt 0 i) s := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    have hx0 : 0<x := by omega
    have h1 := ih x (by omega) (by omega) hxN
    have h2 := ih (x-1) (by omega) (by omega) (by omega)
    have hw : rectWeight (fromStationary N s) (n+1) x=weights s (reflectedAt (n+1) x) := by
      unfold rectWeight fromStationary
      change weights s (reversedSite (time N (n+1),time N x))=weights s (reflectedAt (n+1) x)
      congr 1
      apply Prod.ext <;> simp [reversedSite,reflectedAt,time_val hn,time_val hxN]
    rw [layerValue,if_neg hx0.ne',h1,h2,hw]
    have H := stationary_centered_recurrence p q s (reflectedAt (n+1) x) (reflectedAt 0 i) (h _)
    rw [reflectedAt_north,reflectedAt_east n x hx0] at H
    exact H.symm

theorem stationary_winner_exact (N n x i : ℕ) (hn : n≤N) (hx : n≤x)
    (hxN : x+n≤N) (p q : ℝ) (s : State) (h : ∀ x,Update x s) :
    let Z := pinnedStationaryInput p q i s
    let ω := fromStationary N s
    let a := winnerSegment Z ω q (p-q) n x hn hxN
    Z (Seg.startPos a)+prefixScore (Seg.env a ω) q (p-q) (winnerPath Z ω q (p-q) n x hn hxN) n=
      centered p q (reflectedAt n x) (reflectedAt 0 i) s := by
  dsimp only
  rw [←winnerPath_value]
  exact stationary_layer_value N n x i hn hx (by omega) p q s h

#print axioms stationary_centered_recurrence
#print axioms stationary_winner_exact
end KpzJumpAudit.FiniteLPP
