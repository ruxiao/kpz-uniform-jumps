import JumpAncestorPathBounds
import JumpStationaryWindowLower

noncomputable section
open Classical MeasureTheory Set
namespace KpzJumpAudit.FiniteLPP

/-- Transfer a good lower bound from a stationary competitor to the
actual winner from any other centered input, on exactly the same
weights. Both input barriers are pinned at the same anchor. -/
theorem ancestor_competitor_lower {N T x : ℕ} (hTN : T≤N) (hxN : x+T≤N)
    (μ : Measure ℝᵒᵈ)
    (b d K κ x0 z : ℝ) (hκ : 0<κ) (hz : 1≤z)
    (hW : 0<timeWidth T μ b d K)
    (ω : Site N→ℝᵒᵈ) (hstrip : ω∉normalizedTerminalStrip N T μ b d K κ x0 z)
    (Y Z : ℕ→ℝ)
    (hY : ∀ x : ℕ, |Y x|/timeScale T μ b d≤z+(κ/4)*|(x:ℝ)-x0|/timeWidth T μ b d K)
    (hZ : ∀ x : ℕ, |Z x|/timeScale T μ b d≤z+(κ/4)*|(x:ℝ)-x0|/timeWidth T μ b d K)
    (a : Segment N) (p : Path (Seg.len a) ⟨Seg.disp a,by have := Seg.dispBound a;omega⟩)
    (ha0 : Seg.startTime a=0) (haT : Seg.len a=T) (haX : Seg.endPos a=x)
    (hend : let v := (preferredPos T μ b d:ℝ)/T
      x0≤Seg.pathMoving a p v (Seg.len a) ∧ Seg.pathMoving a p v (Seg.len a)≤x0+timeWidth T μ b d K)
    (hlower : -2*z*timeScale T μ b d≤prefixScore (Seg.env a ω) b d p (Seg.len a)+Y (Seg.startPos a)) :
    let c := winnerSegment Z ω b d T x hTN hxN;
    -(8+κ)*z*timeScale T μ b d≤
      prefixScore (Seg.env c ω) b d (winnerPath Z ω b d T x hTN hxN) T+Z (Seg.startPos c) := by
  dsimp only
  let W := (timeWidth T μ b d K:ℝ)
  let A := timeScale T μ b d
  let R := 8*z/κ+1/2
  have hWp : 0<W := by unfold W;exact_mod_cast hW
  have hA : 0<A := (by norm_num : (0:ℝ)<1).trans_le (timeScale_ge_one T μ b d)
  have hat : Seg.endTime a≤T := by unfold Seg.endTime;omega
  obtain ⟨_,hs,_⟩ := ancestor_path_all_bounds μ b d K κ x0 z 2 hκ hz (by norm_num) hW
    ω hstrip a p ha0 hat hend Y hY hlower
  change |(Seg.startPos a:ℝ)-x0|≤(2*(2+2)*z/κ+1/2+1)*W at hs
  have hs' : |(Seg.startPos a:ℝ)-x0|≤(R+1)*W := by
    convert hs using 1 <;> unfold R <;> ring
  have HB (F : ℕ→ℝ) (hF : ∀ x : ℕ, |F x|/A≤z+(κ/4)*|(x:ℝ)-x0|/W) :
      |F (Seg.startPos a)|≤(3+3*κ/8)*z*A := by
    have h := hF (Seg.startPos a)
    have hh := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs' (by positivity : 0≤κ/4)) hWp.le
    have he : (κ/4)*((R+1)*W)/W=2*z+3*κ/8 := by
      unfold R
      field_simp <;> ring
    rw [he] at hh
    apply (div_le_iff₀ hA).mp
    nlinarith only [h,hh,mul_nonneg hκ.le (show 0≤z-1 by linarith)]
  have hY' := (le_abs_self (Y (Seg.startPos a))).trans (HB Y hY)
  have hZ' := (neg_le_abs (Z (Seg.startPos a))).trans (HB Z hZ)
  have h := winnerPath_optimal Z ω b d T x hTN hxN a p ha0 haT haX
  let c := winnerSegment Z ω b d T x hTN hxN
  let P := winnerPath Z ω b d T x hTN hxN
  change Z (Seg.startPos a)+prefixScore (Seg.env a ω) b d p (Seg.len a)≤
    Z (Seg.startPos c)+prefixScore (Seg.env c ω) b d P T at h
  change -(8+κ)*z*A≤prefixScore (Seg.env c ω) b d P T+Z (Seg.startPos c)
  have hn : 0≤κ*z*A := by positivity
  nlinarith only [hY',hZ',h,hlower,hn]

#print axioms ancestor_competitor_lower
end KpzJumpAudit.FiniteLPP
