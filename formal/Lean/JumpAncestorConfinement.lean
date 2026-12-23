import JumpTerminalConfinementDet
import JumpWinnerOptimal

noncomputable section
open Classical MeasureTheory Set
namespace KpzJumpAudit.FiniteLPP

/-- Deterministic simultaneous upper bound for arbitrary centered
initial input anchored at the moving terminal window's left endpoint.
Uses the terminal strip bound twice, preserving the path diameter. -/
theorem ancestor_path_penalty {N T : ℕ} (μ : Measure ℝᵒᵈ)
    (b d K κ x0 z : ℝ) (hκ : 0<κ) (hW : 0<timeWidth T μ b d K)
    (ω : Site N→ℝᵒᵈ) (hstrip : ω∉normalizedTerminalStrip N T μ b d K κ x0 z)
    (a : Segment N) (p : Path (Seg.len a) ⟨Seg.disp a,by have := Seg.dispBound a;omega⟩)
    (h0 : Seg.startTime a=0) (hT : Seg.endTime a≤T)
    (hend : let v := (preferredPos T μ b d:ℝ)/T
      x0≤Seg.pathMoving a p v (Seg.len a) ∧ Seg.pathMoving a p v (Seg.len a)≤x0+timeWidth T μ b d K)
    (Z : ℕ→ℝ)
    (hinput : |Z (Seg.startPos a)|/timeScale T μ b d≤z+(κ/4)*|(Seg.startPos a:ℝ)-x0|/timeWidth T μ b d K)
    (i j : ℕ) (hi : i≤Seg.len a) (hj : j≤Seg.len a) :
    let v := (preferredPos T μ b d:ℝ)/T
    (prefixScore (Seg.env a ω) b d p (Seg.len a)+Z (Seg.startPos a))/timeScale T μ b d+
      (κ/2)*|Seg.pathMoving a p v i-Seg.pathMoving a p v j|/timeWidth T μ b d K≤2*z+κ/4 := by
  dsimp only
  let v := (preferredPos T μ b d:ℝ)/T
  let W := (timeWidth T μ b d K:ℝ)
  let A := timeScale T μ b d
  let S := prefixScore (Seg.env a ω) b d p (Seg.len a)
  let D := |Seg.pathMoving a p v i-Seg.pathMoving a p v j|
  let E := |Seg.pathMoving a p v (Seg.len a)-Seg.pathMoving a p v 0|
  have hW' : 0<W := by unfold W;exact_mod_cast hW
  have hA : 0<A := (by norm_num : (0:ℝ)<1).trans_le (timeScale_ge_one T μ b d)
  have hS (i' j' : ℕ) (hi' : i'≤Seg.len a) (hj' : j'≤Seg.len a) :
      S/A+κ*|Seg.pathMoving a p v i'-Seg.pathMoving a p v j'|/W≤z := by
    by_contra! h
    apply hstrip
    refine ⟨a,p,i',j',hi',hj',hT,hend.1,hend.2,?_⟩
    simpa only [prefix_zero,sub_zero] using h
  have hD : S/A+κ*D/W≤z := hS i j hi hj
  have hE : S/A+κ*E/W≤z := hS (Seg.len a) 0 le_rfl (Nat.zero_le _)
  have hx : Seg.pathMoving a p v 0=Seg.startPos a := by rw [Seg.pathMoving_zero,h0];simp
  have hdist : |(Seg.startPos a:ℝ)-x0|≤E+W := by
    have h := abs_add_le (Seg.pathMoving a p v 0-Seg.pathMoving a p v (Seg.len a))
      (Seg.pathMoving a p v (Seg.len a)-x0)
    rw [show Seg.pathMoving a p v 0-Seg.pathMoving a p v (Seg.len a)+(Seg.pathMoving a p v (Seg.len a)-x0)=
      Seg.pathMoving a p v 0-x0 by ring,
      abs_sub_comm (Seg.pathMoving a p v 0) (Seg.pathMoving a p v (Seg.len a)),hx] at h
    have h' : |Seg.pathMoving a p v (Seg.len a)-x0|≤W := abs_le.mpr
      ⟨by linarith only [hend.1,hW'.le],by linarith only [hend.2]⟩
    have he : E=|Seg.pathMoving a p v (Seg.len a)-(Seg.startPos a:ℝ)| := by unfold E;rw [hx]
    rw [he]
    exact h.trans (add_le_add le_rfl h')
  have hI' : Z (Seg.startPos a)/A≤z+(κ/4)*(E+W)/W := by
    have h1 := div_le_div_of_nonneg_right (le_abs_self (Z (Seg.startPos a))) hA.le
    have h2 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdist (by positivity : 0≤κ/4)) hW'.le
    change |Z (Seg.startPos a)|/A≤z+(κ/4)*|(Seg.startPos a:ℝ)-x0|/W at hinput
    linarith only [h1,h2,hinput]
  rw [show (κ/4)*(E+W)/W=(κ/4)*E/W+κ/4 by field_simp] at hI'
  rw [show κ*D/W=2*((κ/2)*D/W) by ring] at hD
  rw [show κ*E/W=4*((κ/4)*E/W) by ring] at hE
  have hE0 : 0≤(κ/4)*E/W := by positivity
  change (S+Z (Seg.startPos a))/A+(κ/2)*D/W≤2*z+κ/4
  rw [add_div]
  linarith only [hD,hE,hI',hE0]

/-- Once a simultaneous lower bound for the optimum is proved by
stationary competitors, the upper penalized bound confines every
winning path's diameter. No separately chosen maximizing path. -/
theorem ancestor_diameter_from_value (S Z A W κ D z C : ℝ)
    (hA : 0<A) (hW : 0<W) (hκ : 0<κ)
    (hupper : (S+Z)/A+(κ/2)*D/W≤2*z+κ/4)
    (hlower : -C*z*A≤S+Z) :
    D≤(2*(C+2)*z/κ+1/2)*W := by
  have hlow := (le_div_iff₀ hA).mpr hlower
  have h := (div_le_iff₀ hW).mp (show (κ/2)*D/W≤(C+2)*z+κ/4 by linarith)
  apply (mul_le_mul_iff_right₀ (show 0<κ/2 by positivity)).mp
  calc
    (κ/2)*D≤((C+2)*z+κ/4)*W := h
    _=(κ/2)*((2*(C+2)*z/κ+1/2)*W) := by field_simp <;> ring

#print axioms ancestor_path_penalty
#print axioms ancestor_diameter_from_value
end KpzJumpAudit.FiniteLPP
