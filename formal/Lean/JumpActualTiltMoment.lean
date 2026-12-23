import JumpActualTiltState

noncomputable section
open Classical MeasureTheory Set Real LPP LPP.Shape LPP.Landscape LPP.Directional LPP.Stationary LPP.Profile
open scoped ENNReal
namespace KpzJumpAudit

/-- The moment estimates of the recovering law transfer to the
actual profile on the original weight field (any time and anchor). -/
theorem actual_tilt_increment_moment {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {ν : ProbabilityMeasure State} {B : BusemannField} {p C d : ℝ}
    (hν : RecoveringLaw (iidLaw μ) ν) (hrep : Represents μ p ν B)
    (hmax : MaxBound μ p ν C) (hd : slope μ p=d) (t : ℤ) :
    let X := fun i ω=>H t (actualTiltState B ω) i-d*(i:ℝ)
    ∀ r : ℝ,1≤r→∀ (i : ℤ) (k : ℕ),0<k→
      eLpNorm (X (i+k)-X i) (ENNReal.ofReal r) (iid μ)≤
        ENNReal.ofReal (C*r*Real.sqrt (k:ℝ)) := by
  dsimp only
  intro r hr i k hk
  let q := price μ p
  have hd' : p-q=d := hd
  let G : State→ℝ := fun s=>H t s (i+k)-H t s i-d*(k:ℝ)
  have hG : Measurable G :=
    (((measurable_pi_apply (i+(k:ℤ))).comp (measurable_H t)).sub
      ((measurable_pi_apply i).comp (measurable_H t))).sub measurable_const
  have hp := actualTiltState_preserving hν hrep
  have H₁ : eLpNorm G (ENNReal.ofReal r) (ν:Measure State)≤ENNReal.ofReal (C*r*Real.sqrt (k:ℝ)) := by
    refine (eLpNorm_mono_real (g:=centeredMax p q (-(site i t)) (1,-1) k) hG.aestronglyMeasurable ?_).trans ?_
    · intro s
      have H := pinned_sub_le_centeredMax p q t i (k:=k) (i:=i+k) (by simp) s
      rw [Real.norm_eq_abs]
      unfold G
      rw [hd'] at H
      simp only [pinned,pin,Int.cast_add,Int.cast_natCast,add_sub_cancel_left] at H
      convert H using 2 <;> ring
    · exact hmax (-(site i t)) (1,-1) (Or.inr (Or.inr rfl)) r hr k
  have He : (fun ω=>H t (actualTiltState B ω) (i+k)-d*↑(i+(k:ℤ))) -
      (fun ω=>H t (actualTiltState B ω) i-d*(i:ℝ))=G ∘ actualTiltState B := by
    funext ω
    simp [G,Int.cast_add]
    ring
  rw [He,eLpNorm_comp_measurePreserving hG.aestronglyMeasurable hp]
  exact H₁

#print axioms actual_tilt_increment_moment
end KpzJumpAudit
