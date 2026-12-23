import JumpDisjointHighMeasurable
import JumpStationaryMean
import Mathlib.MeasureTheory.Measure.Prod

noncomputable section
open Classical MeasureTheory Set LPP.Stationary
namespace KpzJumpAudit.FiniteLPP

variable {Ω : Type*} [MeasurableSpace Ω]

/-- BKR witnesses live entirely in the future iid array, independently
of the auxiliary recovering input and of the arbitrary initial field. -/
theorem ancestor_product_tail {N : ℕ} {J : Type*} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {ν : ProbabilityMeasure State} (hν : RecoveringLaw (iidLaw μ) ν)
    (ρ : Measure Ω) [IsProbabilityMeasure ρ] (bins : Finset J)
    (P : J→Segment N→Prop) (b d : ℝ) (H : J→ℝ)
    (δ ε : ℝ) (hδ : 0≤δ) (k : ℕ) (bad many : Set (State×Ω))
    (hbad : ((ν:Measure State).prod ρ).real bad≤ε)
    (hprob : ∀ j∈bins,(Measure.infinitePi (fun _ : Site N=>(μ:Measure ℝᵒᵈ))).real
      (segEvent N (P j) b d (H j))≤δ)
    (hinc : many ⊆ bad ∪ {s | fromStationary N s.1∈⋃ j∈bins,disjointHighPaths (P j) b d (H j) k}) :
    ((ν:Measure State).prod ρ).real many≤ε+(bins.card:ℝ)*δ^k := by
  let M := Measure.infinitePi (fun _ : Site N=>(μ:Measure ℝᵒᵈ))
  let Q := (ν:Measure State).prod ρ
  let E := ⋃ j∈bins,disjointHighPaths (P j) b d (H j) k
  letI hd : IsProbabilityMeasure (μ:Measure ℝᵒᵈ) := inferInstanceAs (IsProbabilityMeasure μ)
  have hE : MeasurableSet E := by
    unfold E
    exact Finset.measurableSet_biUnion bins (fun j hj=>disjointHighPaths_measurable (P j) b d (H j) k)
  have hpre : Q.real {s | fromStationary N s.1∈E}=M.real E := by
    have hp := (stationary_site_law N μ hν).comp (measurePreserving_fst (μ:=(ν:Measure State)) (ν:=ρ))
    unfold Measure.real
    exact congrArg ENNReal.toReal (hp.measure_preimage hE.nullMeasurableSet)
  have hB (j : J) (hj : j∈bins) : M.real (disjointHighPaths (P j) b d (H j) k)≤δ^k :=
    @high_segments_disjoint_probability N (μ:Measure ℝᵒᵈ) hd (P j) b d (H j) δ hδ (hprob j hj) k
  have hU : M.real E≤(bins.card:ℝ)*δ^k := by
    calc
      _≤∑ j∈bins,M.real (disjointHighPaths (P j) b d (H j) k) := measureReal_biUnion_finset_le _ _
      _≤∑ _j∈bins,δ^k := Finset.sum_le_sum hB
      _=_ := by simp
  change Q.real many≤_
  exact (measureReal_mono (μ:=Q) hinc).trans ((measureReal_union_le _ _).trans
    (add_le_add hbad (hpre.le.trans hU)))

#print axioms ancestor_product_tail
end KpzJumpAudit.FiniteLPP
