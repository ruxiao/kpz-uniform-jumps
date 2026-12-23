import JumpActualWindowBellman

noncomputable section
open Classical MeasureTheory Set LPP.Stationary LPP.Profile
namespace KpzJumpAudit.FiniteLPP

theorem backChain_bounds (P : ℕ→ℕ→ℕ) (hP : ∀ t x,P t x≤x ∧ x≤P t x+1)
    (n x k : ℕ) : backChain P n x k≤x ∧ x≤backChain P n x k+k := by
  induction k with
  | zero=>simp [backChain]
  | succ k ih=>
    rw [backChain]
    have H := hP (n-(k+1)) (backChain P n x k)
    omega

/-- Each finite-window winner is the actual stationary backward trace,
all the way to its true unrestricted ancestor. Padding and x≥n make
the backwards cone complete at every layer. -/
theorem actual_window_backChain (N : ℕ) (ω : Environment) (F : ℤ→Row)
    (hF : ∀ t,F t=update (fun i=>ω (-(LPP.site i t))) (F (t-1)))
    (b d : ℝ) (i n x : ℕ) (hnx : n≤x) (hxN : x≤N) :
    ∀ k≤n,(backChain (winnerParent (actualWindowInput F d i) (actualRect N ω) b d) n x k:ℤ)=
      backTrace F k n x := by
  let P := winnerParent (actualWindowInput F d i) (actualRect N ω) b d
  intro k
  induction k with
  | zero=>intro hk;rfl
  | succ k ih=>
    intro hk
    have H := backChain_bounds P (fun t x=>layerParent_step _ _ _ _ t x) n x k
    change (backChain P n x (k+1):ℤ)=_
    rw [backChain,actual_window_parent N ω F hF b d i (n-(k+1)) (backChain P n x k) (by omega) (by omega),
      backTrace_succ_last,ih (by omega)]
    have ht : ((n-(k+1):ℕ):ℤ)=(n:ℤ)-k-1 := by rw [Nat.cast_sub hk];push_cast;ring
    rw [ht]

theorem actual_window_path_position (N : ℕ) (ω : Environment) (F : ℤ→Row)
    (hF : ∀ t,F t=update (fun i=>ω (-(LPP.site i t))) (F (t-1)))
    (b d : ℝ) (i n x : ℕ) (hn : n≤N) (hnx : n≤x) (hx : x+n≤N) (t : ℕ) (ht : t≤n) :
    let Z := actualWindowInput F d i
    let a := winnerSegment Z (actualRect N ω) b d n x hn hx
    let p := winnerPath Z (actualRect N ω) b d n x hn hx
    (Seg.globalPos a p t:ℤ)=backTrace F (n-t) n x := by
  dsimp only
  unfold Seg.globalPos
  rw [winnerPath_position _ _ _ _ _ _ _ _ _ ht]
  exact actual_window_backChain N ω F hF b d i n x hnx (by omega) (n-t) (by omega)

#print axioms actual_window_path_position
end KpzJumpAudit.FiniteLPP
