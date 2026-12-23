import JumpPairEdges
import JumpUniformJump

set_option maxHeartbeats 1200000
noncomputable section
open Classical MeasureTheory Set Filter Topology LPP LPP.Shape LPP.Landscape
  LPP.Directional LPP.Stationary LPP.Profile
namespace KpzJumpAudit.FiniteLPP

/-- Reversing the parameter requires taking the other one-sided limit. -/
theorem reflected_left_step {f : ℝ → ℝ} (hm : Monotone f) (hf : LocalJumpStep f) :
    LocalJumpStep (fun r => Function.leftLim f (-r)) := by
  let g := fun r => -Function.leftLim f (-r)
  have hmono : Monotone g := fun _ _ h => neg_le_neg (hm.leftLim (neg_le_neg h))
  have hcont (r : ℝ) : ContinuousWithinAt g (Ici r) r := by
    have hl := continuousWithinAt_leftLim_Iic (hm.tendsto_leftLim (-r))
    exact (hl.comp continuousWithinAt_id.neg
      (fun _ h => neg_le_neg (show r ≤ _ from h))).neg
  have hfin (a b : ℝ) : (g '' Icc a b).Finite := by
    refine ((hf.finite (-b-1) (-a)).image (fun x => -x)).subset ?_
    rintro _ ⟨r,hr,rfl⟩
    have hleft : -b-1 < -r := by linarith [hr.2]
    have he := locally_finite_limit hf.finite (hm.tendsto_leftLim (-r))
    obtain ⟨t,het,ht⟩ := (he.and (Ioo_mem_nhdsLT hleft)).exists
    exact ⟨_, ⟨t, ⟨ht.1.le,ht.2.le.trans (neg_le_neg hr.1)⟩, het⟩, rfl⟩
  have hs := mono_step_of_finite hmono (fun r => (hcont r).rightLim_eq) hfin
  simpa only [g,neg_neg] using hs.map₂ hs (fun u _ => -u)

theorem continuousAt_left_of_mono {f : ℝ → ℝ} (hm : Monotone f) {d : ℝ}
    (hc : ContinuousAt f d) : ContinuousAt (Function.leftLim f) d := by
  rw [hm.leftLim.continuousAt_iff_leftLim_eq_rightLim, leftLim_leftLim (hm.tendsto_leftLim d),
    rightLim_leftLim (hm.tendsto_rightLim d)]
  exact hm.continuousAt_iff_leftLim_eq_rightLim.mp hc

/-- The increasing slope parameter is d. The increasing direction
parameter uses r = -d, since the Uniform shape derivative decreases. -/
def orientedSlope (rev : Bool) (r : ℝ) := if rev then -r else r

namespace UniformBusemannFamily
variable (F : UniformBusemannFamily)

def JSide (rev : Bool) (x : LPP.Site) (ω : Environment) (r : ℝ) : ℝ :=
  if rev then Function.leftLim (F.JRight x ω) (-r) else F.JRight x ω r

theorem JSide_measurable (rev : Bool) (x : LPP.Site) :
    Measurable fun p : Environment × ℝ => F.JSide rev x p.1 p.2 := by
  cases rev
  · exact F.JRight_measurable x
  · exact (F.JRight_leftLim_measurable x).comp (measurable_fst.prodMk measurable_snd.neg)

theorem JSide_eq (rev : Bool) (r : ℝ) : ∀ᵐ ω ∂iid uniformWeights, ∀ x,
    F.JSide rev x ω r = F.J x (orientedSlope rev r) ω := by
  refine ae_all_iff.mpr fun x => ?_
  cases rev
  · exact F.JRight_eq x r
  · filter_upwards [F.JRight_continuousAt x (-r),F.JRight_eq x (-r)] with ω hc he
    exact (hc.continuousWithinAt (s := Iic (-r))).leftLim_eq.trans he

theorem JSide_continuousAt (rev : Bool) (r : ℝ) : ∀ᵐ ω ∂iid uniformWeights, ∀ x,
    ContinuousAt (F.JSide rev x ω) r := by
  refine ae_all_iff.mpr fun x => ?_
  cases rev
  · exact F.JRight_continuousAt x r
  · filter_upwards [F.JRight_continuousAt x (-r)] with ω hc
    exact (continuousAt_left_of_mono (F.JRight_mono x ω) hc).comp continuousAt_id.neg

theorem JSide_step (rev : Bool) : ∀ᵐ ω ∂iid uniformWeights, ∀ x,
    LocalJumpStep (F.JSide rev x ω) := by
  filter_upwards [F.JRight_step] with ω hs x
  cases rev
  · exact hs x
  · exact reflected_left_step (F.JRight_mono x ω) (hs x)

#print axioms reflected_left_step
#print axioms JSide_measurable
#print axioms JSide_eq
#print axioms JSide_continuousAt
#print axioms JSide_step
end UniformBusemannFamily
end KpzJumpAudit.FiniteLPP
