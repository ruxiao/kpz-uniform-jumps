import JumpAncestorConfinement

noncomputable section
open Classical MeasureTheory Set
namespace KpzJumpAudit.FiniteLPP

/-- Deterministic form of (17.1) after a lower bound on the optimum:
diameter, start displacement and the absolute actual path score are
controlled together by the common strip and centered input barrier. -/
theorem ancestor_path_all_bounds {N T : ℕ} (μ : Measure ℝᵒᵈ)
    (b d K κ x0 z C : ℝ) (hκ : 0<κ) (hz : 1≤z) (hC : 0≤C)
    (hW : 0<timeWidth T μ b d K)
    (ω : Site N→ℝᵒᵈ) (hstrip : ω∉normalizedTerminalStrip N T μ b d K κ x0 z)
    (a : Segment N) (p : Path (Seg.len a) ⟨Seg.disp a,by have := Seg.dispBound a;omega⟩)
    (h0 : Seg.startTime a=0) (hT : Seg.endTime a≤T)
    (hend : let v := (preferredPos T μ b d:ℝ)/T
      x0≤Seg.pathMoving a p v (Seg.len a) ∧ Seg.pathMoving a p v (Seg.len a)≤x0+timeWidth T μ b d K)
    (Z : ℕ→ℝ)
    (hinput : ∀ x : ℕ, |Z x|/timeScale T μ b d≤z+(κ/4)*|(x:ℝ)-x0|/timeWidth T μ b d K)
    (hlower : -C*z*timeScale T μ b d≤prefixScore (Seg.env a ω) b d p (Seg.len a)+Z (Seg.startPos a)) :
    let v := (preferredPos T μ b d:ℝ)/T
    let W := (timeWidth T μ b d K:ℝ)
    let A := timeScale T μ b d
    let R := 2*(C+2)*z/κ+1/2
    (∀ i j : ℕ,i≤Seg.len a→j≤Seg.len a→|Seg.pathMoving a p v i-Seg.pathMoving a p v j|≤R*W) ∧
    |(Seg.startPos a:ℝ)-x0|≤(R+1)*W ∧
    |prefixScore (Seg.env a ω) b d p (Seg.len a)|/A≤C*z+z+(κ/4)*(R+1) := by
  dsimp only
  let v := (preferredPos T μ b d:ℝ)/T
  let W := (timeWidth T μ b d K:ℝ)
  let A := timeScale T μ b d
  let R := 2*(C+2)*z/κ+1/2
  let S := prefixScore (Seg.env a ω) b d p (Seg.len a)
  have hWp : 0<W := by unfold W;exact_mod_cast hW
  have hA : 0<A := (by norm_num : (0:ℝ)<1).trans_le (timeScale_ge_one T μ b d)
  have hD (i j : ℕ) (hi : i≤Seg.len a) (hj : j≤Seg.len a) : |Seg.pathMoving a p v i-Seg.pathMoving a p v j|≤R*W := by
    have h := ancestor_path_penalty μ b d K κ x0 z hκ hW ω hstrip a p h0 hT hend Z (hinput _) i j hi hj
    exact ancestor_diameter_from_value S (Z (Seg.startPos a)) A W κ _ z C hA hWp hκ h hlower
  have hx : Seg.pathMoving a p v 0=Seg.startPos a := by rw [Seg.pathMoving_zero,h0];simp
  have hs : |(Seg.startPos a:ℝ)-x0|≤(R+1)*W := by
    have h1 := hD 0 (Seg.len a) (Nat.zero_le _) le_rfl
    have h2 : |Seg.pathMoving a p v (Seg.len a)-x0|≤W := abs_le.mpr
      ⟨by linarith only [hend.1,hWp.le],by linarith only [hend.2]⟩
    have hh := abs_add_le (Seg.pathMoving a p v 0-Seg.pathMoving a p v (Seg.len a))
      (Seg.pathMoving a p v (Seg.len a)-x0)
    rw [show Seg.pathMoving a p v 0-Seg.pathMoving a p v (Seg.len a)+(Seg.pathMoving a p v (Seg.len a)-x0)=
      Seg.pathMoving a p v 0-x0 by ring,hx] at hh
    rw [hx] at h1
    exact hh.trans ((add_le_add h1 h2).trans_eq (show R*W+W=(R+1)*W by ring))
  have hZ : |Z (Seg.startPos a)|/A≤z+(κ/4)*(R+1) := by
    have h := hinput (Seg.startPos a)
    change |Z (Seg.startPos a)|/A≤z+(κ/4)*|(Seg.startPos a:ℝ)-x0|/W at h
    have hh := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by positivity : 0≤κ/4)) hWp.le
    have heq : (κ/4)*((R+1)*W)/W=(κ/4)*(R+1) := by field_simp
    rw [heq] at hh
    linarith only [h,hh]
  have hlow := (le_div_iff₀ hA).mpr hlower
  have hhigh : S/A≤z := by
    by_contra! hb'
    apply hstrip
    refine ⟨a,p,0,0,Nat.zero_le _,Nat.zero_le _,hT,hend.1,hend.2,?_⟩
    simpa only [prefix_zero,sub_zero,sub_self,abs_zero,mul_zero,zero_div,add_zero] using hb'
  have hZ' : Z (Seg.startPos a)/A≤z+(κ/4)*(R+1) :=
    (div_le_div_of_nonneg_right (le_abs_self _) hA.le).trans hZ
  refine ⟨hD,hs,?_⟩
  change |S|/A≤C*z+z+(κ/4)*(R+1)
  have he : |S/A|=|S|/A := by rw [abs_div,abs_of_pos hA]
  rw [←he,abs_le]
  change - (C*z+z+(κ/4)*(R+1))≤S/A ∧ S/A≤C*z+z+(κ/4)*(R+1)
  rw [add_div] at hlow
  have hR : 0≤R+1 := by unfold R;positivity
  constructor
  · linarith only [hlow,hZ']
  · nlinarith only [hhigh,mul_nonneg hC (show 0≤z by linarith),mul_nonneg hκ.le hR]

#print axioms ancestor_path_all_bounds
end KpzJumpAudit.FiniteLPP
