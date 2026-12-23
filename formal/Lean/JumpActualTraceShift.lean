import JumpActualTraceScore
import JumpActualBirthShift

noncomputable section
open Classical MeasureTheory Set Filter Topology LPP.Landscape LPP.Stationary LPP.Profile
namespace KpzJumpAudit.FiniteLPP

theorem backTrace_shift (F G : ℤ→Row) (a b : ℤ)
    (h : ∀ t x,rowParent (G t) x+a=rowParent (F (t+b)) (x+a)) (n : ℕ) (t x : ℤ) :
    backTrace G n t x+a=backTrace F n (t+b) (x+a) := by
  induction n generalizing t x with
  | zero=>rfl
  | succ n ih=>
    rw [backTrace,ih,h]
    rw [backTrace,show t-1+b=t+b-1 by ring]

theorem actual_trace_shift {μ : Measure ℝ} [IsProbabilityMeasure μ] {v : ℝ}
    (hv : v∈Ioo (0:ℝ) 1) {B : BusemannField} (hB : BusemannLimit μ v B) (a b : ℤ) :
    ∀ᵐ ω ∂LPP.iid μ,∀ n t x,
    backTrace (fun t=>H t (actualTiltState B (LPP.translate (-(LPP.site a b)) ω))) n t x+a=
      backTrace (fun t=>H t (actualTiltState B ω)) n (t+b) (x+a) := by
  filter_upwards [actual_rowParent_translate hv hB a b] with ω H n t x
  exact backTrace_shift _ _ a b H n t x

theorem actual_trace_score_shift {μ : Measure ℝ} [IsProbabilityMeasure μ] {v : ℝ}
    (hv : v∈Ioo (0:ℝ) 1) {B : BusemannField} (hB : BusemannLimit μ v B) (a t₀ : ℤ) :
    ∀ᵐ ω ∂LPP.iid μ,∀ n t x b d,
      actualTraceScore (LPP.translate (-(LPP.site a t₀)) ω)
        (fun t=>H t (actualTiltState B (LPP.translate (-(LPP.site a t₀)) ω))) b d n t x=
      actualTraceScore ω (fun t=>H t (actualTiltState B ω)) b d n (t+t₀) (x+a) := by
  filter_upwards [actual_trace_shift hv hB a t₀] with ω H n t x b d
  let F := fun t=>LPP.Profile.H t (actualTiltState B ω)
  let G := fun t=>LPP.Profile.H t (actualTiltState B (LPP.translate (-(LPP.site a t₀)) ω))
  change actualTraceScore (LPP.translate (-(LPP.site a t₀)) ω) G b d n t x=actualTraceScore ω F b d n (t+t₀) (x+a)
  have hW (j : ℕ) : LPP.translate (-(LPP.site a t₀)) ω (-(LPP.site (backTrace G j t x) (t-(j:ℤ))))=
      ω (-(LPP.site (backTrace F j (t+t₀) (x+a)) (t+t₀-(j:ℤ)))) := by
    unfold LPP.translate
    rw [neg_site_add,H,show t-(j:ℤ)+t₀=t+t₀-(j:ℤ) by ring]
  unfold actualTraceScore
  simp only [hW]
  have h := H n t x
  change backTrace G n t x+a=backTrace F n (t+t₀) (x+a) at h
  have h' : (backTrace G n t x:ℝ)+a=(backTrace F n (t+t₀) (x+a):ℝ) := by exact_mod_cast h
  push_cast
  rw [←h']
  ring

#print axioms actual_trace_shift
#print axioms actual_trace_score_shift
end KpzJumpAudit.FiniteLPP
