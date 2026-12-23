import JumpAncestorCompetitor

noncomputable section
open Classical MeasureTheory Set LPP.Stationary LPP.Directional
namespace KpzJumpAudit.FiniteLPP

theorem winnerSegment_end {N : ℕ} (Z : ℕ→ℝ) (ω : Site N→ℝᵒᵈ) (b d : ℝ) (n x : ℕ)
    (hn : n≤N) (hx : x+n≤N) :
    Seg.endPos (winnerSegment Z ω b d n x hn hx)=x := by
  change winnerOrigin Z ω b d n x+(x-winnerOrigin Z ω b d n x)=x
  have h := (winnerOrigin_bounds Z ω b d n x).1
  omega

/-- Stationary input pinned at one common anchor, not at a separate
preferred start for every terminal. -/
theorem pinnedStationaryInput_barrier (p q ε A z : ℝ) (W i : ℕ) (s : State)
    (h : s∉directionalBarrierEvent p q (reflectedAt 0 i) (1,-1) W A ε z) :
    ∀ x : ℕ, |pinnedStationaryInput p q i s x|/A≤z+ε*|(x:ℝ)-i|/W := by
  intro x
  let r := (i:ℤ)-(x:ℤ)
  have H : |centered p q (reflectedAt 0 i)
      (reflectedAt 0 i+r • ((1:ℤ),(-1:ℤ))) s|/A-ε*|(r:ℝ)|/W≤z := by
    by_contra! hh
    exact h ⟨r,hh⟩
  rw [←reflectedAt_diff 0 i x] at H
  unfold pinnedStationaryInput
  rw [centered_swap p q s (reflectedAt 0 i) (reflectedAt 0 x),abs_neg]
  have hr : |(r:ℝ)|=|(x:ℝ)-i| := by unfold r;push_cast;rw [abs_sub_comm]
  rw [hr] at H
  linarith only [H]

/-- Simultaneous actual paths version of the deterministic part of
(17.1). Four good events (terminal strip, two input barriers, output
oscillation + preferred lower) suffice. The stationary competitor is
built in the same actual array and uses actual tie-broken paths. -/
theorem ancestor_window_good {N T i : ℕ} (hT : 0<T) (hTN : T≤N)
    (μ : Measure ℝᵒᵈ) (p q K κ z : ℝ) (hκ : 0<κ) (hz : 1≤z)
    (hW : 0<timeWidth T μ q (p-q) K)
    (hi : T≤ i+preferredPos T μ q (p-q))
    (hpad : i+preferredPos T μ q (p-q)+timeWidth T μ q (p-q) K+T≤N)
    (s : State) (hupdate : ∀ x,Update x s) (Z : ℕ→ℝ)
    (hstrip : fromStationary N s∉normalizedTerminalStrip N T μ q (p-q) K κ i z)
    (hY : s∉directionalBarrierEvent p q (reflectedAt 0 i) (1,-1)
       (timeWidth T μ q (p-q) K) (timeScale T μ q (p-q)) (κ/4) z)
    (hZ : ∀ x : ℕ, |Z x|/timeScale T μ q (p-q)≤z+(κ/4)*|(x:ℝ)-i|/timeWidth T μ q (p-q) K)
    (hpreferred : let a := Seg.make N 0 i T (preferredPos T μ q (p-q)) (by omega) (by omega) (preferredPos_le T μ q (p-q));
      -z*timeScale T μ q (p-q)≤Seg.score a (fromStationary N s) q (p-q))
    (hosc : centeredMax p q (reflectedAt T (i+preferredPos T μ q (p-q))) (1,-1)
       (timeWidth T μ q (p-q) K) s≤z*timeScale T μ q (p-q)) :
    let c := preferredPos T μ q (p-q)
    let W := timeWidth T μ q (p-q) K
    let A := timeScale T μ q (p-q)
    let v := (c:ℝ)/T
    let ω := fromStationary N s
    ∀ (x : ℕ) (hx₁ : i+c≤ x) (hx₂ : x≤ i+c+W),
      let a := winnerSegment Z ω q (p-q) T x hTN (by omega)
      let P := winnerPath Z ω q (p-q) T x hTN (by omega)
      let C := 8+κ
      let R := 2*(C+2)*z/κ+1/2
      (∀ j k : ℕ,j≤T→k≤T→ |Seg.pathMoving a P v j-Seg.pathMoving a P v k|≤R*W) ∧
      |prefixScore (Seg.env a ω) q (p-q) P T|/A≤C*z+z+(κ/4)*(R+1) := by
  dsimp only
  let c := preferredPos T μ q (p-q)
  let W := timeWidth T μ q (p-q) K
  let A := timeScale T μ q (p-q)
  let v := (c:ℝ)/T
  let ω := fromStationary N s
  let Y := pinnedStationaryInput p q i s
  intro x hx₁ hx₂
  have hxT : T≤ x := by omega
  have hxN : x+T≤N := by omega
  let aY := winnerSegment Y ω q (p-q) T x hTN hxN
  let PY := winnerPath Y ω q (p-q) T x hTN hxN
  have hval := stationary_window_lower N T i c W hTN (preferredPos_le T μ q (p-q)) hi hpad p q A z s hupdate hpreferred hosc x hx₁ hx₂
  have he := stationary_winner_exact N T x i hTN hxT hxN p q s hupdate
  dsimp only at he
  have hyLower : -2*z*A≤prefixScore (Seg.env aY ω) q (p-q) PY T+Y (Seg.startPos aY) := by
    change Y (Seg.startPos aY)+prefixScore (Seg.env aY ω) q (p-q) PY T=_ at he
    linarith only [hval,he]
  have hend (F : ℕ→ℝ) :
      let a := winnerSegment F ω q (p-q) T x hTN hxN
      let P := winnerPath F ω q (p-q) T x hTN hxN
      (i:ℝ)≤Seg.pathMoving a P v (Seg.len a)∧Seg.pathMoving a P v (Seg.len a)≤ i+W := by
    dsimp only
    rw [Seg.pathMoving_last,winnerSegment_end]
    have ht : Seg.endTime (winnerSegment F ω q (p-q) T x hTN hxN)=T := by change 0+T=T;omega
    rw [ht]
    change (i:ℝ)≤(x:ℝ)-v*T ∧ (x:ℝ)-v*T≤ i+W
    have hv : v*T=c := by unfold v;field_simp
    rw [hv]
    have h1 : (i:ℝ)+c≤ x := by exact_mod_cast hx₁
    have h2 : (x:ℝ)≤ i+c+W := by exact_mod_cast hx₂
    constructor <;> linarith
  have hY' := pinnedStationaryInput_barrier p q (κ/4) A z W i s hY
  have hgeneral := ancestor_competitor_lower hTN hxN μ q (p-q) K κ i z hκ hz hW ω hstrip Y Z hY' hZ
      aY PY rfl rfl (winnerSegment_end ..) (hend Y) hyLower
  let a := winnerSegment Z ω q (p-q) T x hTN hxN
  let P := winnerPath Z ω q (p-q) T x hTN hxN
  have hfinal := ancestor_path_all_bounds μ q (p-q) K κ i z (8+κ) hκ hz (by positivity) hW
    ω hstrip a P rfl (by change 0+T≤T;omega) (hend Z) Z hZ hgeneral
  exact ⟨hfinal.1,hfinal.2.2⟩

#print axioms pinnedStationaryInput_barrier
#print axioms ancestor_window_good
end KpzJumpAudit.FiniteLPP
