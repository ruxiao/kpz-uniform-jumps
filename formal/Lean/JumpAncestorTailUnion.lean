import JumpAncestorBKR

noncomputable section
open Classical MeasureTheory Set
namespace KpzJumpAudit.FiniteLPP

def disjointHighPaths {N : ℕ} (P : Segment N→Prop) (b d H : ℝ) (k : ℕ) :
    Set (Site N→ℝᵒᵈ) :=
  {x | ∃ l : List (Finset (Site N)),l.length=k ∧ l.Pairwise Disjoint ∧
      ∀ S∈l,∃ a : Segment N,P a ∧ ∃ p : Path (Seg.len a) ⟨Seg.disp a,by have := Seg.dispBound a;omega⟩,
        S=Seg.pathArrivalSites a p ∧ H≤prefixScore (Seg.env a x) b d p (Seg.len a)}

/-- Actual BKR union estimate used in §17, conditional only on the deterministic
good-event inclusion and one-path loss bound for each of the finitely many bins. -/
theorem ancestor_tail_union {N : ℕ} {J : Type*} (μ : Measure ℝᵒᵈ) [IsProbabilityMeasure μ]
    (bins : Finset J) (P : J→Segment N→Prop) (b d : ℝ) (H : J→ℝ)
    (δ ε : ℝ) (hδ : 0≤δ) (k : ℕ)
    (bad many : Set (Site N→ℝᵒᵈ))
    (hbad : (Measure.infinitePi (fun _ : Site N=>μ)).real bad≤ε)
    (hprob : ∀ j∈bins,(Measure.infinitePi (fun _ : Site N=>μ)).real (segEvent N (P j) b d (H j))≤δ)
    (hinc : many ⊆ bad ∪ ⋃ j∈bins,disjointHighPaths (P j) b d (H j) k) :
    (Measure.infinitePi (fun _ : Site N=>μ)).real many≤ε+(bins.card:ℝ)*δ^k := by
  let M := Measure.infinitePi (fun _ : Site N=>μ)
  let E := fun j=>disjointHighPaths (P j) b d (H j) k
  have hB (j : J) (hj : j∈bins) : M.real (E j)≤δ^k :=
    high_segments_disjoint_probability μ (P j) b d (H j) δ hδ (hprob j hj) k
  have hu : M.real (⋃ j∈bins,E j)≤(bins.card:ℝ)*δ^k := by
    calc
      _ ≤ ∑ j∈bins,M.real (E j) := measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _j∈bins,δ^k := Finset.sum_le_sum hB
      _ = _ := by simp
  exact (measureReal_mono (μ:=M) hinc).trans ((measureReal_union_le bad _).trans (add_le_add hbad hu))

#print axioms ancestor_tail_union
end KpzJumpAudit.FiniteLPP
