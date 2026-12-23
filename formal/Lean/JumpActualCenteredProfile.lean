import JumpAncestorIntegerStationary
import LPP.Profile.MomentMax
import LPP.Profile.TranslationLaw

noncomputable section
open Classical MeasureTheory Set ProbabilityTheory LPP LPP.Stationary LPP.Profile LPP.Directional
namespace KpzJumpAudit

/-- Centering at the true slope produces exactly the two-sided input
used in the verified integer ancestry model. -/
def centeredProfile (d : ℝ) (s : State) : AncInput := fun i=>Z d i s

theorem centeredProfile_measurable (d : ℝ) : Measurable (centeredProfile d) :=
  Measurable.of_eval fun i=>measurable_Z d i

def centeredProfileLaw (ν : ProbabilityMeasure State) (d : ℝ) : Measure AncInput :=
  (ν:Measure State).map (centeredProfile d)

instance (ν : ProbabilityMeasure State) (d : ℝ) : IsProbabilityMeasure (centeredProfileLaw ν d) :=
  (Measure.isProbabilityMeasure_map_iff (centeredProfile_measurable d).aemeasurable).mpr inferInstance

theorem centeredProfile_shift_preserving {π : ProbabilityMeasure Environment}
    {ν : ProbabilityMeasure State} (hν : RecoveringLaw π ν) (d : ℝ) (a : ℤ) :
    MeasurePreserving (inputShift a) (centeredProfileLaw ν d) (centeredProfileLaw ν d) := by
  have hm : Measurable (inputShift a) := Measurable.of_eval fun i=>
    (measurable_pi_apply (i+a)).sub (measurable_pi_apply a)
  refine ⟨hm,?_⟩
  unfold centeredProfileLaw
  rw [Measure.map_map hm (centeredProfile_measurable d)]
  have he : inputShift a ∘ centeredProfile d = centeredProfile d ∘ shift (-(site a 0)) := by
    funext s i
    exact (Z_shift d i a s).symm
  rw [he,←Measure.map_map (centeredProfile_measurable d) (hν.preserving (-(site a 0))).measurable,
    (hν.preserving (-(site a 0))).map_eq]

theorem centeredProfile_moments {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {ν : ProbabilityMeasure State} {p C : ℝ} (hmax : MaxBound μ p ν C)
    (d : ℝ) (hd : LPP.Shape.slope μ p=d) :
    ∀ r : ℝ,1≤r→∀ k : ℕ,0<k→
      eLpNorm (fun s : AncInput=>s k) (ENNReal.ofReal r) (centeredProfileLaw ν d)≤
        ENNReal.ofReal (C*r*Real.sqrt (k:ℝ)) := by
  intro r hr k hk
  have h := eLpNorm_Z hmax (k:ℤ) hr
  rw [hd] at h
  rw [centeredProfileLaw,eLpNorm_map_measure (measurable_pi_apply (k:ℤ)).aestronglyMeasurable
    (centeredProfile_measurable d).aemeasurable]
  change eLpNorm (Z d (k:ℤ)) (ENNReal.ofReal r) (ν:Measure State)≤ENNReal.ofReal (C*r*Real.sqrt (k:ℝ))
  simpa only [Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) k)] using h

#print axioms centeredProfile_shift_preserving
#print axioms centeredProfile_moments
end KpzJumpAudit
