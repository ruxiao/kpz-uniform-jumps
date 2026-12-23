import JumpStartStripMeas
import JumpSegmentWitness

noncomputable section
open MeasureTheory Set
namespace KpzJumpAudit.FiniteLPP

/-- Every actual path in the good start strip satisfies its own
penalized bound simultaneously, even if its optimizer is not unique. -/
theorem startStrip_good_path {N T : ℕ} (μ : Measure ℝᵒᵈ)
    (b d K κ x0 z : ℝ) {ω : Site N→ℝᵒᵈ}
    (hgood : ω∈(normalizedStartStrip N T μ b d K κ x0 z)ᶜ)
    (a : Segment N) (p : Path (Seg.len a) ⟨Seg.disp a,by have := Seg.dispBound a;omega⟩)
    (hT : Seg.endTime a≤T)
    (hstart : let v := (preferredPos T μ b d:ℝ)/T
      x0≤Seg.pathMoving a p v 0 ∧ Seg.pathMoving a p v 0≤x0+timeWidth T μ b d K)
    (i j : ℕ) (hi : i≤Seg.len a) (hj : j≤Seg.len a) :
    let v := (preferredPos T μ b d:ℝ)/T
    prefixScore (Seg.env a ω) b d p (Seg.len a)/timeScale T μ b d+
       κ*|Seg.pathMoving a p v i-Seg.pathMoving a p v j|/timeWidth T μ b d K≤z := by
  dsimp only
  by_contra! hbad
  apply hgood
  refine ⟨a,p,i,j,hi,hj,hT,hstart.1,hstart.2,?_⟩
  simpa only [prefix_zero,sub_zero] using hbad

/-- If a path from the central interval scores at least −B A, the
same good strip forces its entire moving-coordinate range to stay
within (z+B)/κ width units of its initial point. -/
theorem startStrip_high_path_confines {N T : ℕ} (μ : Measure ℝᵒᵈ)
    (b d K κ x0 z B : ℝ) {ω : Site N→ℝᵒᵈ}
    (hκ : 0<κ) (hW : 0<timeWidth T μ b d K)
    (hgood : ω∈(normalizedStartStrip N T μ b d K κ x0 z)ᶜ)
    (a : Segment N) (p : Path (Seg.len a) ⟨Seg.disp a,by have := Seg.dispBound a;omega⟩)
    (hT : Seg.endTime a≤T)
    (hstart : let v := (preferredPos T μ b d:ℝ)/T
      x0≤Seg.pathMoving a p v 0 ∧ Seg.pathMoving a p v 0≤x0+timeWidth T μ b d K)
    (hhigh : -B*timeScale T μ b d≤prefixScore (Seg.env a ω) b d p (Seg.len a))
    (i : ℕ) (hi : i≤Seg.len a) :
    let v := (preferredPos T μ b d:ℝ)/T
    |Seg.pathMoving a p v i-Seg.pathMoving a p v 0|≤(z+B)/κ*timeWidth T μ b d K := by
  dsimp only
  let v := (preferredPos T μ b d:ℝ)/T
  let A := timeScale T μ b d
  let W := (timeWidth T μ b d K:ℝ)
  have hA : 0<A := (by norm_num : (0:ℝ)<1).trans_le (timeScale_ge_one T μ b d)
  have hw : 0<W := by unfold W; exact_mod_cast hW
  have h := startStrip_good_path μ b d K κ x0 z hgood a p hT hstart i 0 hi (Nat.zero_le _)
  change prefixScore (Seg.env a ω) b d p (Seg.len a)/A+κ*|Seg.pathMoving a p v i-Seg.pathMoving a p v 0|/W≤z at h
  have hh := (le_div_iff₀ hA).mpr hhigh
  have hc := (div_le_iff₀ hw).mp (show κ*|Seg.pathMoving a p v i-Seg.pathMoving a p v 0|/W≤z+B from by linarith)
  apply (mul_le_mul_iff_right₀ hκ).mp
  calc
    κ*|Seg.pathMoving a p v i-Seg.pathMoving a p v 0|≤(z+B)*W := hc
    _ = κ*((z+B)/κ*W) := by field_simp

#print axioms startStrip_good_path
#print axioms startStrip_high_path_confines
end KpzJumpAudit.FiniteLPP
