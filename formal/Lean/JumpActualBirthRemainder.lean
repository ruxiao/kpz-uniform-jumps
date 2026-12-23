import JumpSurvivingBirthRate
import JumpStationaryAncestorBridge

noncomputable section
open Classical MeasureTheory Set Filter Topology LPP LPP.Shape LPP.Landscape LPP.Directional LPP.Stationary LPP.Profile
namespace KpzJumpAudit
open FiniteLPP

theorem backTrace_stationary_shift (s : State) (base : ℤ) (n : ℕ) (x : ℤ) :
    backTrace (fun t=>H t s) n (base+n) x=
      stationaryAncestor (Stationary.shift (-(site 0 base)) s) n x := by
  induction n generalizing x with
  | zero=>rfl
  | succ n ih=>
    have he : base+((n+1:ℕ):ℤ)-1=base+(n:ℤ) := by push_cast;ring
    rw [backTrace,he,ih,stationaryAncestor]
    congr 1
    unfold stationaryParent rowParent
    rw [H_shift,H_shift,add_zero,add_zero,add_comm (n:ℤ) base]
    simp only [sub_lt_sub_iff_right]

theorem actual_zero_label_remainder {μ : Measure ℝ} [IsProbabilityMeasure μ] {v p : ℝ}
    (hv : v∈Ioo (0:ℝ) 1) {B C : BusemannField} {ν : ProbabilityMeasure State}
    (hν : RecoveringLaw (iidLaw μ) ν) (hrep : Represents μ p ν B)
    (hlim : DirectionalLimit ν v) (base : ℤ) (n : ℕ) (b d : ℝ) :
    (iid μ).real {s | ∃ x,actualPairLabel B C base n s x=(0,0)}≤
      iidSurvivalRate μ (centeredProfileLaw ν d) b d n := by
  let f := fun ω=>Stationary.shift (-(site 0 base)) (actualTiltState B ω)
  have hf : MeasurePreserving f (iid μ) (ν:Measure State) :=
    (hν.preserving (-(site 0 base))).comp (actualTiltState_preserving hν hrep)
  let E : Set State := {s | ∃ x,stationaryAncestor s n x=0}
  have hE : MeasurableSet E := by
    have he : E=⋃ x : ℤ,{s | stationaryAncestor s n x=0} := by ext s;simp [E]
    rw [he]
    exact MeasurableSet.iUnion fun x=>measurableSet_eq_fun (stationaryAncestor_measurable n x) measurable_const
  have hsub : {s | ∃ x,actualPairLabel B C base n s x=(0,0)}⊆f ⁻¹' E := by
    rintro ω ⟨x,hx⟩
    exact ⟨x,(backTrace_stationary_shift (actualTiltState B ω) base n x).symm.trans
      (pairLabel_zero_ancestor _ _ _ _ _ _ hx)⟩
  have HR : (ν:Measure State).real E=iidSurvivalRate μ (centeredProfileLaw ν d) b d n := by
    let g : State→AncState := fun s=>(centeredProfile d s,positiveFutureNoise s)
    have hg := centeredProfile_future_preserving hν hv hlim d
    let A : Set AncState := {s | ∃ x,positiveAncestor b d n s x=0}
    have hA : MeasurableSet A := by
      have he : A=⋃ x : ℤ,{s | positiveAncestor b d n s x=0} := by ext s;simp [A]
      rw [he]
      exact MeasurableSet.iUnion fun x=>measurableSet_eq_fun (positiveAncestor_measurable b d n x) measurable_const
    have he : E=ᵐ[(ν:Measure State)] g ⁻¹' A := by
      filter_upwards [H_update hν] with s Hs
      change (∃ x,stationaryAncestor s n x=0) ↔ ∃ x,positiveAncestor b d n (g s) x=0
      apply exists_congr
      intro x
      change stationaryAncestor s n x=0 ↔ positiveAncestor b d n (centeredProfile d s,positiveFutureNoise s) x=0
      rw [stationary_intAncestor s Hs]
    rw [measureReal_congr he]
    have hp := congrArg ENNReal.toReal (hg.measure_preimage hA.nullMeasurableSet)
    -- positive-index reindexing preserves the exact survival event
    let P := (centeredProfileLaw ν d).prod (Measure.infinitePi (fun _ : ℕ×ℤ=>μ))
    change (ν:Measure State).real (g ⁻¹' A)=P.real A at hp
    rw [hp]
    let h := Prod.map (id : AncInput→AncInput) positiveNoise
    have hh : MeasurePreserving h P P := (MeasurePreserving.id (centeredProfileLaw ν d)).prod (positiveNoise_preserving μ)
    have hpre : h ⁻¹' A={s | ∃ x,stateAncestor b d n s x=0} := by
      ext s
      change (∃ x,positiveAncestor b d n (s.1,positiveNoise s.2) x=0)↔∃ x,stateAncestor b d n s x=0
      simp only [positiveAncestor_eq]
    unfold iidSurvivalRate
    rw [←hpre]
    exact (congrArg ENNReal.toReal (hh.measure_preimage hA.nullMeasurableSet)).symm
  calc
    _≤(iid μ).real (f ⁻¹' E) := measureReal_mono hsub
    _=(ν:Measure State).real E := congrArg ENNReal.toReal (hf.measure_preimage hE.nullMeasurableSet)
    _=_ := HR

#print axioms backTrace_stationary_shift
#print axioms actual_zero_label_remainder
end KpzJumpAudit
