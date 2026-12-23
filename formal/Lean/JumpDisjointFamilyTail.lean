import JumpAncestorProductTail
import JumpDisjointFamilyGoodBins

noncomputable section
open Classical MeasureTheory Set
namespace KpzJumpAudit.FiniteLPP

/-- A finite iid probability bound for arbitrary environment-selected
disjoint-packing events, with an explicit exceptional event.
The deterministic witness inclusion, not independence of paths,
is all that is needed to apply BKR. -/
theorem disjoint_family_tail {N : ℕ} {J : Type*} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (bins : Finset J) (P : J→Segment N→Prop) (b d : ℝ) (H : J→ℝ)
    (δ ε : ℝ) (hδ : 0≤δ) (k : ℕ) (bad many : Set (Site N→ℝᵒᵈ))
    (hbad : (Measure.infinitePi (fun _ : Site N=>(μ:Measure ℝᵒᵈ))).real bad≤ε)
    (hprob : ∀ j∈bins,(Measure.infinitePi (fun _ : Site N=>(μ:Measure ℝᵒᵈ))).real
      (segEvent N (P j) b d (H j))≤δ)
    (hinc : many ⊆ bad ∪ ⋃ j∈bins,disjointHighPaths (P j) b d (H j) k) :
    (Measure.infinitePi (fun _ : Site N=>(μ:Measure ℝᵒᵈ))).real many≤ε+(bins.card:ℝ)*δ^k := by
  let M := Measure.infinitePi (fun _ : Site N=>(μ:Measure ℝᵒᵈ))
  let E := ⋃ j∈bins,disjointHighPaths (P j) b d (H j) k
  letI hd : IsProbabilityMeasure (μ:Measure ℝᵒᵈ) := inferInstanceAs (IsProbabilityMeasure μ)
  have hB (j : J) (hj : j∈bins) : M.real (disjointHighPaths (P j) b d (H j) k)≤δ^k :=
    @high_segments_disjoint_probability N (μ:Measure ℝᵒᵈ) hd (P j) b d (H j) δ hδ (hprob j hj) k
  have hU : M.real E≤(bins.card:ℝ)*δ^k := by
    calc
      _≤∑ j∈bins,M.real (disjointHighPaths (P j) b d (H j) k) := measureReal_biUnion_finset_le _ _
      _≤∑ _j∈bins,δ^k := Finset.sum_le_sum hB
      _=_ := by simp
  exact (measureReal_mono (μ:=M) hinc).trans ((measureReal_union_le _ _).trans (add_le_add hbad hU))

#print axioms disjoint_family_tail
end KpzJumpAudit.FiniteLPP
