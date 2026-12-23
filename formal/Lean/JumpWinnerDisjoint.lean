import JumpWinnerOptimal
import JumpAncestorBKR

noncomputable section
open Classical MeasureTheory Set
namespace KpzJumpAudit.FiniteLPP

/-- Distinct origins of genuinely optimal, tie-broken winners give
disjoint arrival certificates. This applies to every initial input
and every deterministic environment, not only continuous iid weights. -/
theorem distinct_winner_arrivals {N : ℕ} (Z : ℕ→ℝ) (ω : Site N→ℝᵒᵈ) (b d : ℝ)
    (n x y : ℕ) (hn : n≤N) (hx : x+n≤N) (hy : y+n≤N)
    (h : winnerOrigin Z ω b d n x≠winnerOrigin Z ω b d n y) :
    Disjoint (Seg.pathArrivalSites (winnerSegment Z ω b d n x hn hx) (winnerPath Z ω b d n x hn hx))
      (Seg.pathArrivalSites (winnerSegment Z ω b d n y hn hy) (winnerPath Z ω b d n y hn hy)) := by
  let a := winnerSegment Z ω b d n x hn hx
  let c := winnerSegment Z ω b d n y hn hy
  let p := winnerPath Z ω b d n x hn hx
  let q := winnerPath Z ω b d n y hn hy
  apply Finset.disjoint_left.mpr
  intro w hw hw'
  obtain ⟨v,hv,hev⟩ := Finset.mem_image.mp hw
  obtain ⟨v',hv',hev'⟩ := Finset.mem_image.mp hw'
  obtain ⟨t,ht0,ht,rfl⟩ := segment_visitor p 0 n v hv
  obtain ⟨s,hs0,hs,rfl⟩ := segment_visitor q 0 n v' hv'
  have he := hev.trans hev'.symm
  have htime := congrArg (fun v : Site N=>v.1.val) he
  change 0+min t n=0+min s n at htime
  rw [min_eq_left ht,min_eq_left hs] at htime
  have hts : t=s := by omega
  subst s
  have hpos := congrArg (fun v : Site N=>v.2.val) he
  change Seg.startPos a+(vertex p t).2.val=Seg.startPos c+(vertex q t).2.val at hpos
  rw [winnerPath_position Z ω b d n x hn hx t ht,winnerPath_position Z ω b d n y hn hy t ht] at hpos
  exact distinct_ancestor_chains (winnerParent Z ω b d) n x y h t ht hpos

#print axioms distinct_winner_arrivals
end KpzJumpAudit.FiniteLPP
