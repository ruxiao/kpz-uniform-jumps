import JumpActualBirthRemainder
import Mathlib.Topology.Algebra.InfiniteSum.Real

noncomputable section
open Classical MeasureTheory Set Filter Topology LPP LPP.Shape LPP.Landscape LPP.Directional LPP.Stationary LPP.Profile
namespace KpzJumpAudit
open FiniteLPP

/-- The depth-n birth budget, now expressed in actual stationary
survival events of the origin at each age. -/
theorem actual_birth_partial_sum {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : ConditionB μ)
    {v w p q : ℝ} (hv : v∈Ioo (0:ℝ) 1) (hw : w∈Ioo (0:ℝ) 1) (hwv : w≤v)
    {B C : BusemannField} {ν ξ : ProbabilityMeasure State}
    (hB : BusemannLimit μ v B) (hC : BusemannLimit μ w C)
    (hν : RecoveringLaw (iidLaw μ) ν) (hξ : RecoveringLaw (iidLaw μ) ξ)
    (hrepB : Represents μ p ν B) (hrepC : Represents μ q ξ C)
    (hlimB : DirectionalLimit ν v) (hlimC : DirectionalLimit ξ w) (n : ℕ) (b d : ℝ) :
    let D := {s | actualPairDifference B C s 0 (-1)<actualPairDifference B C s 0 0}
    let f := fun k=>(iid μ).real (actualBirthSurvival B C k)
    (∑ k∈Finset.range n,f k)≤(iid μ).real D ∧
      (iid μ).real D≤(∑ k∈Finset.range n,f k)+iidSurvivalRate μ (centeredProfileLaw ν d) b d n := by
  let Q := fun j=>(iid μ).real {s | ∃ x,actualPairLabel B C (-(n:ℤ)) n s x=(j,0)}
  let f := fun k=>(iid μ).real (actualBirthSurvival B C k)
  have H := actual_finite_separation hμ hv hw hwv hB hC hν hξ hrepB hrepC hlimB hlimC (-(n:ℤ)) n
  dsimp only at H ⊢
  rw [neg_add_cancel] at H
  change (∑ k∈Finset.range n,Q (k+1))≤_ ∧ _≤(∑ k∈Finset.range n,Q (k+1))+Q 0 at H
  have he : (∑ k∈Finset.range n,Q (k+1))=∑ k∈Finset.range n,f k := by
    calc
      _=∑ k∈Finset.range n,f (n-1-k) := by
        apply Finset.sum_congr rfl
        intro k hk
        have hk' := Finset.mem_range.mp hk
        have HH := actual_birth_label_intensity hv hw hB hC hrepB.1 hrepC.1 (-(n:ℤ)) n (k+1) (by omega) (by omega)
        change Q (k+1)=f (n-(k+1)) at HH
        rw [HH,show n-(k+1)=n-1-k by omega]
      _=_ := Finset.sum_range_reflect f n
  rw [he] at H
  have Hrem := actual_zero_label_remainder (C:=C) hv hν hrepB hlimB (-(n:ℤ)) n b d
  exact ⟨H.1,H.2.trans (add_le_add_right Hrem _)⟩

/-- Exact infinite separation identity (4.2), provided the actual
single-direction ancestor survival rate vanishes. This hypothesis
is discharged separately by the verified Uniform width estimates. -/
theorem actual_separation_identity {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : ConditionB μ)
    {v w p q : ℝ} (hv : v∈Ioo (0:ℝ) 1) (hw : w∈Ioo (0:ℝ) 1) (hwv : w≤v)
    {B C : BusemannField} {ν ξ : ProbabilityMeasure State}
    (hB : BusemannLimit μ v B) (hC : BusemannLimit μ w C)
    (hν : RecoveringLaw (iidLaw μ) ν) (hξ : RecoveringLaw (iidLaw μ) ξ)
    (hrepB : Represents μ p ν B) (hrepC : Represents μ q ξ C)
    (hlimB : DirectionalLimit ν v) (hlimC : DirectionalLimit ξ w) (b d : ℝ)
    (hR : Tendsto (iidSurvivalRate μ (centeredProfileLaw ν d) b d) atTop (𝓝 0)) :
    let f := fun k=>(iid μ).real (actualBirthSurvival B C k)
    Summable f ∧
      (iid μ).real {s | actualPairDifference B C s 0 (-1)<actualPairDifference B C s 0 0}=∑' k,f k := by
  dsimp only
  let f := fun k=>(iid μ).real (actualBirthSurvival B C k)
  let D := {s | actualPairDifference B C s 0 (-1)<actualPairDifference B C s 0 0}
  have H (n : ℕ) := actual_birth_partial_sum hμ hv hw hwv hB hC hν hξ hrepB hrepC hlimB hlimC n b d
  have hs : Summable f := summable_of_sum_range_le (fun _=>measureReal_nonneg) (fun n=>(H n).1)
  have hlim := hs.hasSum.tendsto_sum_nat
  have hLo : (iid μ).real D≤∑' k,f k := by
    have hsum := hlim.add hR
    rw [add_zero] at hsum
    exact ge_of_tendsto hsum (Filter.Eventually.of_forall fun n=>(H n).2)
  have hHi : ∑' k,f k≤(iid μ).real D := hs.tsum_le_of_sum_range_le fun n=>(H n).1
  exact ⟨hs,le_antisymm hLo hHi⟩

#print axioms actual_birth_partial_sum
#print axioms actual_separation_identity
end KpzJumpAudit
