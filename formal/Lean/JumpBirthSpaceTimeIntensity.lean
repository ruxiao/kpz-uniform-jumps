import JumpDisjointTiltBirths

noncomputable section
open Classical MeasureTheory Set LPP LPP.Shape LPP.Landscape LPP.Directional LPP.Stationary LPP.Profile
namespace KpzJumpAudit

def actualBirthAt (B C : BusemannField) (k : ℕ) (t x : ℤ) : Set Environment :=
  {ω | ∃ y,actualPairLabel B C (t-1) (k+1) ω y=(1,x)}

/-- Translation of the true survival event in both station and layer,
with the same underlying iid array, not independent replicas. -/
theorem birthAt_intensity {μ : Measure ℝ} [IsProbabilityMeasure μ] {v w : ℝ}
    (hv : v∈Ioo (0:ℝ) 1) (hw : w∈Ioo (0:ℝ) 1)
    {B C : BusemannField} (hB : BusemannLimit μ v B) (hC : BusemannLimit μ w C)
    (hBm : Measurable B) (hCm : Measurable C) (k : ℕ) (t x : ℤ) :
    (iid μ).real (actualBirthAt B C k t x)=(iid μ).real (actualBirthSurvival B C k) := by
  let E := actualBirthSurvival B C k
  let f := translate (-(site x t))
  have hpre : actualBirthAt B C k t x=ᵐ[iid μ] f ⁻¹' E := by
    filter_upwards [actualPairLabel_shift hv hw hB hC x t] with ω H
    change (∃ y,actualPairLabel B C (t-1) (k+1) ω y=(1,x)) ↔
      ∃ y,actualPairLabel B C (-1) (k+1) (f ω) y=(1,0)
    have H' (y : ℤ) : ((actualPairLabel B C (-1) (k+1) (f ω) y).1,
        (actualPairLabel B C (-1) (k+1) (f ω) y).2+x)=actualPairLabel B C (t-1) (k+1) ω (y+x) := by
      simpa only [f,show (-1:ℤ)+t=t-1 by omega] using H (-1) (k+1) y
    constructor
    · rintro ⟨y,hy⟩
      refine ⟨y-x,?_⟩
      have HH := H' (y-x)
      rw [sub_add_cancel,hy] at HH
      have hf := congrArg (fun p : ℕ×ℤ=>p.1) HH
      have hs := congrArg (fun p : ℕ×ℤ=>p.2) HH
      change (actualPairLabel B C (-1) (k+1) (f ω) (y-x)).2+x=x at hs
      exact Prod.ext (show (actualPairLabel B C (-1) (k+1) (f ω) (y-x)).1=1 from hf)
        (show (actualPairLabel B C (-1) (k+1) (f ω) (y-x)).2=0 by omega)
    · rintro ⟨y,hy⟩
      refine ⟨y+x,?_⟩
      have HH := H' y
      rw [hy] at HH
      simpa using HH.symm
  rw [measureReal_congr hpre]
  exact congrArg ENNReal.toReal ((iid_translate μ (-(site x t))).measure_preimage
    (actualBirthSurvival_measurable B C hBm hCm k).nullMeasurableSet)

theorem actualBirthAt_measurable (B C : BusemannField) (hB : Measurable B) (hC : Measurable C)
    (k : ℕ) (t x : ℤ) : MeasurableSet (actualBirthAt B C k t x) := by
  have he : actualBirthAt B C k t x=⋃ y : ℤ,{s | actualPairLabel B C (t-1) (k+1) s y=(1,x)} := by
    ext s;simp [actualBirthAt]
  rw [he]
  exact MeasurableSet.iUnion fun y=>measurableSet_eq_fun (actualPairLabel_measurable B C hB hC _ _ _) measurable_const

/-- For any deterministic finite space-time set, the expected number
of surviving birth sites is its cardinality times the origin rate. -/
theorem birthAt_expected_count {μ : Measure ℝ} [IsProbabilityMeasure μ] {v w : ℝ}
    (hv : v∈Ioo (0:ℝ) 1) (hw : w∈Ioo (0:ℝ) 1)
    {B C : BusemannField} (hB : BusemannLimit μ v B) (hC : BusemannLimit μ w C)
    (hBm : Measurable B) (hCm : Measurable C) (k : ℕ) (S : Finset (ℤ×ℤ)) :
    (∫ ω,∑ z∈S,(actualBirthAt B C k z.1 z.2).indicator (fun _=>(1:ℝ)) ω ∂iid μ)=
      S.card*(iid μ).real (actualBirthSurvival B C k) := by
  rw [integral_finsetSum _ (fun z _=>(integrable_const 1).indicator
    (actualBirthAt_measurable B C hBm hCm k z.1 z.2))]
  calc
    _=∑ z∈S,(iid μ).real (actualBirthSurvival B C k) := by
      apply Finset.sum_congr rfl
      intro z hz
      rw [integral_indicator_const _ (actualBirthAt_measurable B C hBm hCm k z.1 z.2),smul_eq_mul,mul_one]
      exact birthAt_intensity hv hw hB hC hBm hCm k z.1 z.2
    _=_ := by simp

#print axioms birthAt_intensity
#print axioms birthAt_expected_count
end KpzJumpAudit
