import JumpPairLabelTrace
import JumpActualFiniteSeparation

noncomputable section
open Classical MeasureTheory Set Filter Topology LPP LPP.Shape LPP.Landscape LPP.Directional LPP.Stationary LPP.Profile
namespace KpzJumpAudit

theorem pairLabel_cut (F G : ℤ→Row) (base : ℤ) (n j : ℕ) (hj : 0<j) (hjn : j≤n) (x y : ℤ) :
    pairLabel F G base n x=(j,y) ↔
      pairLabel F G (base+(j:ℤ)-1) (n-j+1) x=(1,y) := by
  rw [pairLabel_trace F G base n j hj hjn,pairLabel_trace F G _ _ 1 (by omega) (by omega)]
  have h : base+(j:ℤ)-1+((n-j+1:ℕ):ℤ)=base+(n:ℤ) := by
    push_cast [Nat.cast_sub hjn];ring
  rw [h,show n-j+1-1=n-j by omega,show base+(j:ℤ)-1+(1:ℕ)=base+j by push_cast;ring]

/-- Birth at the origin, with a common branch surviving k later
steps. This is the actual manuscript event, expressed by the
equivalent finite label event to guarantee measurability. -/
def actualBirthSurvival (B C : BusemannField) (k : ℕ) : Set Environment :=
  {s | ∃ x,actualPairLabel B C (-1) (k+1) s x=(1,0)}

theorem actualBirthSurvival_trace (B C : BusemannField) (k : ℕ) (ω : Environment) :
    ω∈actualBirthSurvival B C k ↔
      ∃ x, (∀ i≤k,backTrace (fun t=>H t (actualTiltState B ω)) i k x=
        backTrace (fun t=>H t (actualTiltState C ω)) i k x) ∧
        backTrace (fun t=>H t (actualTiltState B ω)) k k x=0 ∧
        pairBirth (fun t=>H t (actualTiltState B ω)) (fun t=>H t (actualTiltState C ω)) 0 0 := by
  unfold actualBirthSurvival actualPairLabel
  simp only [mem_setOf_eq]
  apply exists_congr
  intro x
  rw [pairLabel_trace _ _ (-1) (k+1) 1 (by omega) (by omega)]
  rw [show k+1-1=k by omega]
  have ht : (-1:ℤ)+((k+1:ℕ):ℤ)=k := by push_cast;ring
  rw [ht]
  norm_num

theorem actualBirthSurvival_measurable (B C : BusemannField) (hB : Measurable B) (hC : Measurable C) (k : ℕ) :
    MeasurableSet (actualBirthSurvival B C k) := by
  have he : actualBirthSurvival B C k=⋃ x : ℤ,{s | actualPairLabel B C (-1) (k+1) s x=(1,0)} := by
    ext s;simp [actualBirthSurvival]
  rw [he]
  exact MeasurableSet.iUnion fun x=>measurableSet_eq_fun (actualPairLabel_measurable B C hB hC _ _ _) measurable_const

theorem actual_birth_label_intensity {μ : Measure ℝ} [IsProbabilityMeasure μ] {v w : ℝ}
    (hv : v∈Ioo (0:ℝ) 1) (hw : w∈Ioo (0:ℝ) 1)
    {B C : BusemannField} (hB : BusemannLimit μ v B) (hC : BusemannLimit μ w C)
    (hBm : Measurable B) (hCm : Measurable C) (base : ℤ) (n j : ℕ) (hj : 0<j) (hjn : j≤n) :
    (iid μ).real {s | ∃ x,actualPairLabel B C base n s x=(j,0)}=
      (iid μ).real (actualBirthSurvival B C (n-j)) := by
  let E := actualBirthSurvival B C (n-j)
  let f := translate (-(site 0 (base+j)))
  have hpre : {s | ∃ x,actualPairLabel B C base n s x=(j,0)}=ᵐ[iid μ] f ⁻¹' E := by
    filter_upwards [actualPairLabel_shift hv hw hB hC 0 (base+j)] with ω H
    change (∃ x,actualPairLabel B C base n ω x=(j,0))↔ f ω∈E
    unfold E actualBirthSurvival
    simp only [mem_setOf_eq]
    apply exists_congr
    intro x
    have HH := H (-1) (n-j+1) x
    simp only [add_zero] at HH
    have ht : (-1:ℤ)+(base+j)=base+j-1 := by ring
    rw [ht] at HH
    have he : actualPairLabel B C (-1) (n-j+1) (f ω) x=
        actualPairLabel B C (base+j-1) (n-j+1) ω x := by
      simpa only [f,add_zero,Prod.mk.eta] using HH
    rw [he]
    exact pairLabel_cut _ _ base n j hj hjn x 0
  rw [measureReal_congr hpre]
  exact congrArg ENNReal.toReal ((iid_translate μ (-(site 0 (base+j)))).measure_preimage
    (actualBirthSurvival_measurable B C hBm hCm _).nullMeasurableSet)

#print axioms pairLabel_cut
#print axioms actual_birth_label_intensity
end KpzJumpAudit
