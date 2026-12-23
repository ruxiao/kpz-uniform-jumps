import JumpMiddleFar
import JumpDrift

noncomputable section
open MeasureTheory Set
namespace KpzJumpAudit.FiniteLPP

/-- On the good terminal strip and input barrier events, every path
has a linearly penalized upper bound, even after maximizing over its
start. The proof splits the strip penalty between end displacement
and the requested pair of internal times. -/
theorem terminal_path_penalized {N : ℕ} (T h : ℕ) (μ : Measure ℝᵒᵈ) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ w ∂μ,0≤OrderDual.ofDual w ∧ OrderDual.ofDual w≤1)
    (b d K κ x0 z : ℝ) (hK : 3≤K) (hκ : 0<κ) (hz : 0≤z) (hT : 0<T)
    (ω : Site N → ℝᵒᵈ) (hgood : ω ∉ normalizedTerminalStrip N T μ b d K κ x0 z)
    (a : Segment N) (p : Path (Seg.len a) ⟨Seg.disp a,by have := Seg.dispBound a;omega⟩)
    (ha : Seg.len a=h) (ht : Seg.endTime a≤ T)
    (hw : let v := (preferredPos T μ b d:ℝ)/T
      x0≤Seg.pathMoving a p v (Seg.len a) ∧
        Seg.pathMoving a p v (Seg.len a)≤x0+timeWidth T μ b d K)
    (I : ℝ) (hI : let A := timeScale T μ b d
      let W := timeWidth T μ b d K
      |I|/A≤z+(κ/4)*|(Seg.disp a:ℝ)-preferredPos h μ b d|/W)
    (i j : ℕ) (hi : i≤Seg.len a) (hj : j≤Seg.len a) :
    let v := (preferredPos T μ b d:ℝ)/T
    let A := timeScale T μ b d
    let W := timeWidth T μ b d K
    (prefixScore (Seg.env a ω) b d p (Seg.len a)+I)/A+
      (κ/2)*|Seg.pathMoving a p v i-Seg.pathMoving a p v j|/W≤2*z+κ/2 := by
  let v := (preferredPos T μ b d:ℝ)/T
  let A := timeScale T μ b d
  let W := timeWidth T μ b d K
  have hA : 0<A := (by norm_num : (0:ℝ)<1).trans_le (timeScale_ge_one T μ b d)
  have hW : 0<(W:ℝ) := by
    exact_mod_cast timeWidth_pos T μ hμ b d K (by linarith : 1≤K)
  let S := prefixScore (Seg.env a ω) b d p (Seg.len a)
  let D := |Seg.pathMoving a p v i-Seg.pathMoving a p v j|
  let E := |(Seg.disp a:ℝ)-v*h|
  have hS (i' j' : ℕ) (hi' : i'≤Seg.len a) (hj' : j'≤Seg.len a) :
      S/A+κ*|Seg.pathMoving a p v i'-Seg.pathMoving a p v j'|/W≤z := by
    by_contra! H
    apply hgood
    refine ⟨a,p,i',j',hi',hj',ht,hw.1,hw.2,?_⟩
    rw [prefix_zero,sub_zero]
    exact H
  have hD : S/A+κ*D/W≤z := hS i j hi hj
  have hE : S/A+κ*E/W≤z := by
    have H := hS (Seg.len a) 0 le_rfl (Nat.zero_le _)
    have hdiff : Seg.pathMoving a p v (Seg.len a)-Seg.pathMoving a p v 0=(Seg.disp a:ℝ)-v*h := by
      rw [Seg.pathMoving_zero,Seg.pathMoving_last]
      unfold Seg.endPos Seg.endTime
      push_cast
      rw [ha]
      ring
    rwa [hdiff] at H
  have hhT : h≤ T := by unfold Seg.endTime at ht;omega
  have hDrift := preferredPos_linear_drift T hT μ hμ b d K hK h hhT
  have hDist : |(Seg.disp a:ℝ)-preferredPos h μ b d|≤E+2*W := by
    have H := abs_add_le ((Seg.disp a:ℝ)-v*h) (v*h-preferredPos h μ b d)
    have H' : |v*h-(preferredPos h μ b d:ℝ)|≤2*W := by rw [abs_sub_comm];exact hDrift
    rw [show (Seg.disp a:ℝ)-v*h+(v*h-preferredPos h μ b d)=(Seg.disp a:ℝ)-preferredPos h μ b d by ring] at H
    change |(Seg.disp a:ℝ)-preferredPos h μ b d|≤E+2*W; change |(Seg.disp a:ℝ)-preferredPos h μ b d|≤E+|v*h-preferredPos h μ b d| at H; linarith only [H,H']
  have hI' : I/A≤z+(κ/4)*(E+2*W)/W := by
    have H := div_le_div_of_nonneg_right (le_abs_self I) hA.le
    have hh := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hDist (by positivity : 0≤κ/4)) hW.le
    change |I|/A≤z+(κ/4)*|(Seg.disp a:ℝ)-preferredPos h μ b d|/W at hI; linarith only [H,hI,hh]
  have hsplit : (κ/4)*(E+2*W)/W=(κ/4)*E/W+κ/2 := by field_simp;ring
  rw [hsplit] at hI'
  have hDsplit : κ*D/W=2*((κ/2)*D/W) := by ring
  have hEsplit : κ*E/W=4*((κ/4)*E/W) := by ring
  rw [hDsplit] at hD
  rw [hEsplit] at hE
  have hE0 : 0≤(κ/4)*E/W := by positivity
  change (S+I)/A+(κ/2)*D/W≤2*z+κ/2
  rw [add_div]
  linarith only [hD,hE,hI',hE0]

#print axioms terminal_path_penalized
end KpzJumpAudit.FiniteLPP
