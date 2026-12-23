import JumpActualPairLabels
import JumpActualBirthShift
import JumpLabelClassStart

noncomputable section
open Classical MeasureTheory Set Filter Topology LPP LPP.Shape LPP.Landscape LPP.Directional LPP.Stationary LPP.Profile
namespace KpzJumpAudit

theorem pairLabel_shift (F G F' G' : ℤ→Row) (a b : ℤ)
    (hF : ∀ t x,rowParent (F' t) x+a=rowParent (F (t+b)) (x+a))
    (hG : ∀ t x,rowParent (G' t) x+a=rowParent (G (t+b)) (x+a))
    (base : ℤ) (n : ℕ) (x : ℤ) :
    ((pairLabel F' G' base n x).1,(pairLabel F' G' base n x).2+a)=
      pairLabel F G (base+b) n (x+a) := by
  induction n generalizing x with
  | zero=>rfl
  | succ n ih=>
    rw [pairLabel_succ,pairLabel_succ]
    have he : pairBirth F' G' (base+(n+1:ℕ)) x ↔
        pairBirth F G (base+b+(n+1:ℕ)) (x+a) := by
      unfold pairBirth
      have H := hF (base+(n+1:ℕ)-1) x
      have H' := hG (base+(n+1:ℕ)-1) x
      rw [show base+((n+1:ℕ):ℤ)-1+b=base+b+((n+1:ℕ):ℤ)-1 by ring] at H H'
      omega
    by_cases h : pairBirth F' G' (base+(n+1:ℕ)) x
    · rw [if_pos h,if_pos (he.mp h)]
    · rw [if_neg h,if_neg (fun h'=>h (he.mpr h'))]
      have H := ih (rowParent (F' (base+n)) x)
      rw [hF,show base+(n:ℤ)+b=base+b+(n:ℤ) by ring] at H
      exact H

def actualPairLabel (B C : BusemannField) (base : ℤ) (n : ℕ) (ω : Environment) (x : ℤ) :=
  pairLabel (fun t=>H t (actualTiltState B ω)) (fun t=>H t (actualTiltState C ω)) base n x

theorem actualPairLabel_measurable (B C : BusemannField) (hB : Measurable B) (hC : Measurable C)
    (base : ℤ) (n : ℕ) (x : ℤ) :
    Measurable fun ω=>actualPairLabel B C base n ω x := by
  exact pairLabel_measurable _ _
    (fun t x=>(measurable_pi_apply x).comp ((measurable_H t).comp (actualTiltState_measurable B hB)))
    (fun t x=>(measurable_pi_apply x).comp ((measurable_H t).comp (actualTiltState_measurable C hC))) base n x

theorem actualPairLabel_shift {μ : Measure ℝ} [IsProbabilityMeasure μ] {v w : ℝ}
    (hv : v∈Ioo (0:ℝ) 1) (hw : w∈Ioo (0:ℝ) 1)
    {B C : BusemannField} (hB : BusemannLimit μ v B) (hC : BusemannLimit μ w C)
    (a b : ℤ) :
    ∀ᵐ ω ∂iid μ,∀ base n x,
      let L := actualPairLabel B C base n (translate (-(site a b)) ω) x
      (L.1,L.2+a)=actualPairLabel B C (base+b) n ω (x+a) := by
  filter_upwards [actual_rowParent_translate hv hB a b,actual_rowParent_translate hw hC a b] with ω HB HC base n x
  exact pairLabel_shift _ _ _ _ a b HB HC base n x

theorem actual_label_transport_shift {μ : Measure ℝ} [IsProbabilityMeasure μ] {v w : ℝ}
    (hv : v∈Ioo (0:ℝ) 1) (hw : w∈Ioo (0:ℝ) 1)
    {B C : BusemannField} (hB : BusemannLimit μ v B) (hC : BusemannLimit μ w C)
    (hBm : Measurable B) (hCm : Measurable C) (base : ℤ) (n j k : ℕ) :
    let L := actualPairLabel B C base n
    (iid μ).real {s | L s k=(j,0) ∧ labelStart (L s) k} =
      (iid μ).real {s | L s 0=(j,-(k:ℤ)) ∧ labelStart (L s) 0} := by
  dsimp only
  let L := actualPairLabel B C base n
  let E : Set Environment := {s | L s 0=(j,-(k:ℤ)) ∧ labelStart (L s) 0}
  have hE : MeasurableSet E :=
    (measurableSet_eq_fun (actualPairLabel_measurable B C hBm hCm base n 0) measurable_const).inter
      ((measurableSet_eq_fun (actualPairLabel_measurable B C hBm hCm base n (0-1))
        (actualPairLabel_measurable B C hBm hCm base n 0)).compl)
  let f := translate (-(site k 0))
  have hpre : {s | L s k=(j,0) ∧ labelStart (L s) k}=ᵐ[iid μ] f ⁻¹' E := by
    filter_upwards [actualPairLabel_shift hv hw hB hC k 0] with ω H
    have H0 := H base n 0
    have H1 := H base n (-1)
    simp only [add_zero,zero_add] at H0 H1
    have h1 : -1+(k:ℤ)=(k:ℤ)-1 := by omega
    rw [h1] at H1
    change (L ω k=(j,0) ∧ labelStart (L ω) k) ↔
      L (f ω) 0=(j,-(k:ℤ)) ∧ labelStart (L (f ω)) 0
    change ((L (f ω) 0).1,(L (f ω) 0).2+k)=L ω k at H0
    change ((L (f ω) (-1)).1,(L (f ω) (-1)).2+k)=L ω ((k:ℤ)-1) at H1
    unfold labelStart
    have he : L ω k=(j,0) ↔ L (f ω) 0=(j,-(k:ℤ)) := by
      rw [←H0]
      constructor
      · intro h
        have hf := congrArg (fun p : ℕ×ℤ=>p.1) h
        have hs := congrArg (fun p : ℕ×ℤ=>p.2) h
        change (L (f ω) 0).2+k=0 at hs
        exact Prod.ext (show (L (f ω) 0).1=j from hf) (show (L (f ω) 0).2=-(k:ℤ) by omega)
      · intro h;rw [h];simp
    have hs : L ω ((k:ℤ)-1)=L ω k ↔ L (f ω) (0-1)=L (f ω) 0 := by
      rw [←H0,←H1]
      constructor
      · intro h
        have hf := congrArg (fun p : ℕ×ℤ=>p.1) h
        have hs := congrArg (fun p : ℕ×ℤ=>p.2) h
        change (L (f ω) (-1)).2+k=(L (f ω) 0).2+k at hs
        rw [show (0:ℤ)-1=-1 by norm_num]
        exact Prod.ext (show (L (f ω) (-1)).1=(L (f ω) 0).1 from hf)
          (show (L (f ω) (-1)).2=(L (f ω) 0).2 by omega)
      · intro h;rw [show (0:ℤ)-1=-1 by norm_num] at h;rw [h]
    exact and_congr he hs.not
  change (iid μ).real {s | L s k=(j,0) ∧ labelStart (L s) k}=(iid μ).real E
  rw [measureReal_congr hpre]
  exact congrArg ENNReal.toReal ((iid_translate μ (-(site k 0))).measure_preimage hE.nullMeasurableSet)

#print axioms actualPairLabel_shift
#print axioms actual_label_transport_shift
end KpzJumpAudit
