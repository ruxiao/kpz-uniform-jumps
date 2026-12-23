import JumpPairLabelShift
import JumpLabelFiniteSeparation

noncomputable section
open Classical MeasureTheory Set Filter Topology LPP LPP.Shape LPP.Landscape LPP.Directional LPP.Stationary LPP.Profile
namespace KpzJumpAudit

def actualPairDifference (B C : BusemannField) (ω : Environment) (t x : ℤ) : ℝ :=
  H t (actualTiltState C ω) x-H t (actualTiltState B ω) x

theorem actual_pairLabel_geometry {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : ConditionB μ)
    {v w p q : ℝ} (hv : v∈Ioo (0:ℝ) 1) (hw : w∈Ioo (0:ℝ) 1) (hwv : w≤v)
    {B C : BusemannField} {ν ξ : ProbabilityMeasure State}
    (hB : BusemannLimit μ v B) (hC : BusemannLimit μ w C)
    (hν : RecoveringLaw (iidLaw μ) ν) (hξ : RecoveringLaw (iidLaw μ) ξ)
    (hrepB : Represents μ p ν B) (hrepC : Represents μ q ξ C)
    (hlimB : DirectionalLimit ν v) (hlimC : DirectionalLimit ξ w) :
    ∀ᵐ ω ∂iid μ,∀ base n,
      let L := actualPairLabel B C base n ω
      let Z := actualPairDifference B C ω (base+n)
      (∀ x y z : ℤ,x≤y→y≤z→L x=L z→L x=L y) ∧
      (∀ x : ℤ,(L (x-1)≠L x ∧ 0<(L x).1→Z (x-1)<Z x) ∧
        (Z (x-1)<Z x→L (x-1)≠L x)) := by
  have htiesB := (actualTiltState_preserving hν hrepB).quasiMeasurePreserving.ae
    (stationary_profile_no_tie (conditionB_no_atom hμ) hν hv hlimB)
  have htiesC := (actualTiltState_preserving hξ hrepC).quasiMeasurePreserving.ae
    (stationary_profile_no_tie (conditionB_no_atom hμ) hξ hw hlimC)
  filter_upwards [actual_direction_profile_order hw hv hwv hC hB,
    actualTiltState_update hν hrepB,actualTiltState_update hξ hrepC,htiesB,htiesC] with ω Ho Hb Hc HtB HtC base n
  let F := fun t=>H t (actualTiltState B ω)
  let G := fun t=>H t (actualTiltState C ω)
  apply pairLabel_interval_increment F G
  · intro t
    exact monotone_int_of_le_succ fun i=>by have HH := Ho t i;change F t (i+1)-F t i≤G t (i+1)-G t i at HH;linarith
  · intro t x
    change (rowParent (F (t-1)) x=rowParent (G (t-1)) x ∧
      G t x-F t x=G (t-1) (rowParent (F (t-1)) x)-F (t-1) (rowParent (F (t-1)) x)) ∨
      (rowParent (F (t-1)) x=x-1 ∧ rowParent (G (t-1)) x=x ∧
      G (t-1) (x-1)-F (t-1) (x-1)<G t x-F t x ∧ G t x-F t x<G (t-1) x-F (t-1) x)
    have hF : F t=update (fun i=>ω (-(site i t))) (F (t-1)) := Hb t
    have hG : G t=update (fun i=>ω (-(site i t))) (G (t-1)) := Hc t
    -- rewrite only the value at t, not the old layer
    have HH := birth_or_copy (fun i=>ω (-(site i t))) (F (t-1)) (G (t-1))
      (fun i=>by have K := Ho (t-1) (i-1);rw [show i-1+1=i by omega] at K;exact K)
      x (HtB (t-1) x) (HtC (t-1) x)
    dsimp only at HH
    rw [←hF,←hG] at HH
    exact HH

/-- True jointly coupled finite-depth separation, with the exact sum
of surviving birth-label probabilities and the unmarked-label remainder. -/
theorem actual_finite_separation {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : ConditionB μ)
    {v w p q : ℝ} (hv : v∈Ioo (0:ℝ) 1) (hw : w∈Ioo (0:ℝ) 1) (hwv : w≤v)
    {B C : BusemannField} {ν ξ : ProbabilityMeasure State}
    (hB : BusemannLimit μ v B) (hC : BusemannLimit μ w C)
    (hν : RecoveringLaw (iidLaw μ) ν) (hξ : RecoveringLaw (iidLaw μ) ξ)
    (hrepB : Represents μ p ν B) (hrepC : Represents μ q ξ C)
    (hlimB : DirectionalLimit ν v) (hlimC : DirectionalLimit ξ w) (base : ℤ) (n : ℕ) :
    let L := actualPairLabel B C base n
    let Q := fun j=>(iid μ).real {s | ∃ x,L s x=(j,0)}
    let D := {s | actualPairDifference B C s (base+n) (-1)<actualPairDifference B C s (base+n) 0}
    (∑ k∈Finset.range n,Q (k+1))≤(iid μ).real D ∧
      (iid μ).real D≤(∑ k∈Finset.range n,Q (k+1))+Q 0 := by
  dsimp only
  let L := actualPairLabel B C base n
  let Z := fun s=>actualPairDifference B C s (base+n)
  have hZ (x : ℤ) : Measurable fun s=>Z s x :=
    (((measurable_pi_apply x).comp ((measurable_H _).comp (actualTiltState_measurable C hrepC.1))).sub
      ((measurable_pi_apply x).comp ((measurable_H _).comp (actualTiltState_measurable B hrepB.1))))
  let D : Set Environment := {s | Z s (-1)<Z s 0}
  have hg := actual_pairLabel_geometry hμ hv hw hwv hB hC hν hξ hrepB hrepC hlimB hlimC
  apply label_finite_separation (iid μ) L n D (measurableSet_lt (hZ _) (hZ _))
  · exact actualPairLabel_measurable B C hrepB.1 hrepC.1 base n
  · exact Filter.Eventually.of_forall fun s x=>(pairLabel_bounds _ _ base n x).2
  · exact hg.mono fun s H=>(H base n).1
  · exact Filter.Eventually.of_forall fun s=>(pairLabel_bounds _ _ base n 0).1
  · exact hg.mono fun s H=>(H base n).2 0
  · intro j k hj hk
    exact actual_label_transport_shift hv hw hB hC hrepB.1 hrepC.1 base n j k

#print axioms actual_pairLabel_geometry
#print axioms actual_finite_separation
end KpzJumpAudit
