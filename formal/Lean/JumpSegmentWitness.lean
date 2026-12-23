import JumpSegmentBackward
import JumpFarUnion

noncomputable section
open MeasureTheory Set LPP.Disjoint
namespace KpzJumpAudit.FiniteLPP

theorem segEvent_lower {N : ℕ} (P : Segment N → Prop) (b d H : ℝ) :
    IsLowerSet (segEvent N P b d H) := by
  intro x x' hh hx
  obtain ⟨a,ha,hs⟩ := hx
  exact ⟨a,ha,hs.trans (endpointScore_antitone _ b d (fun v => hh (translateSite N (Seg.startTime a) (Seg.startPos a) (Seg.len a) (Seg.timeBound a) (Seg.spaceBound a) v)))⟩

/-- The witness of a high segment consists of the arrivals on one
attained maximizing path. Changes to every other coordinate leave
that segment's score above the threshold, not just almost surely. -/
theorem segEvent_arrival_certificate {N : ℕ} (P : Segment N → Prop) (b d H : ℝ)
    (x : Site N → ℝᵒᵈ) (a : Segment N) (ha : P a) (hs : H≤Seg.score a x b d) :
    ∃ S : Finset (Site N), x∈certified (segEvent N P b d H) S ∧
      ∀ v∈S, Seg.startTime a<layer v ∧ layer v≤Seg.endTime a := by
  let n := Seg.len a
  let e : Fin (n+1) := ⟨Seg.disp a,by have := Seg.dispBound a;omega⟩
  obtain ⟨p,hp⟩ := endpointScore_attained e (Seg.env a x) b d
  let S := (segmentSites p 0 n).image (translateSite N (Seg.startTime a) (Seg.startPos a) n (Seg.timeBound a) (Seg.spaceBound a))
  refine ⟨S,?_,?_⟩
  · intro y hy
    refine ⟨a,ha,?_⟩
    have hscore : prefixScore (Seg.env a y) b d p n=prefixScore (Seg.env a x) b d p n := by
      rw [prefix_plane _ b d p n le_rfl,prefix_plane _ b d p n le_rfl]
      have hsum : (∑ j ∈ Finset.range n, OrderDual.ofDual (Seg.env a y (vertex p (j+1)))) =
          (∑ j ∈ Finset.range n, OrderDual.ofDual (Seg.env a x (vertex p (j+1)))) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hv : translateSite N (Seg.startTime a) (Seg.startPos a) n (Seg.timeBound a) (Seg.spaceBound a) (vertex p (j+1)) ∈ S := by
          apply Finset.mem_image.mpr
          refine ⟨_,?_,rfl⟩
          apply Finset.mem_image.mpr
          exact ⟨j,Finset.mem_Ico.mpr ⟨Nat.zero_le _,Finset.mem_range.mp hj⟩,rfl⟩
        change OrderDual.ofDual (y _) = OrderDual.ofDual (x _)
        rw [hy _ hv]
      rw [hsum]
    have hupper : prefixScore (Seg.env a y) b d p n≤Seg.score a y b d :=
      Finset.le_sup' (s := Finset.univ) (fun p : Path n e => prefixScore (Seg.env a y) b d p n) (Finset.mem_univ p)
    change H≤endpointScore e (Seg.env a x) b d at hs
    linarith only [hs,hp,hscore,hupper]
  · intro v hv
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨r,hr0,hrn,rfl⟩ := segment_visitor p 0 n w hw
    change Seg.startTime a<Seg.startTime a+(vertex p r).1.val ∧
      Seg.startTime a+(vertex p r).1.val≤Seg.endTime a
    rw [show (vertex p r).1.val=r from layer_vertex p r hrn]
    unfold Seg.endTime
    omega

/-- Mixed-event BK inequality for ordinary increasing score events
represented on the order-dual real weight space. -/
theorem lowerEvents_multiBox_le {ι : Type*} [Fintype ι] (μ : ι → Measure ℝᵒᵈ)
    [∀ i, IsProbabilityMeasure (μ i)] {L : List (Set (ι → ℝᵒᵈ))}
    (hL : ∀ E∈L, IsLowerSet E) (hm : ∀ E∈L, MeasurableSet E) :
    (Measure.infinitePi μ).real (multiBox L) ≤ (L.map (Measure.infinitePi μ).real).prod := by
  let μ' : ι → Measure ℝᵒᵈᵒᵈ := μ
  let hprob : ∀ i, IsProbabilityMeasure (μ' i) := fun i => inferInstanceAs (IsProbabilityMeasure (μ i))
  have hcoin : ∀ y : ι → ℝᵒᵈᵒᵈ, ∃ n : ℕ, ∀ i, (OrderDual.toDual (OrderDual.toDual (-(n:ℝ))))≤y i := by
    intro y
    classical
    obtain ⟨n,hn⟩ := exists_nat_ge (∑ i : ι, |OrderDual.ofDual (OrderDual.ofDual (y i))|)
    refine ⟨n,fun i => ?_⟩
    change -(n:ℝ)≤OrderDual.ofDual (OrderDual.ofDual (y i))
    have hh := (Finset.single_le_sum
      (f := fun j : ι => |OrderDual.ofDual (OrderDual.ofDual (y j))|)
      (fun j _ => abs_nonneg _) (Finset.mem_univ i)).trans hn
    linarith only [neg_abs_le (OrderDual.ofDual (OrderDual.ofDual (y i))),hh]
  exact @KpzJumpAudit.multiBox_le_prod_coinitial ι ℝᵒᵈᵒᵈ _ _ _
    (fun n => OrderDual.toDual (OrderDual.toDual (-(n:ℝ)))) hcoin μ' hprob L
    (fun E he _ _ h => hL E he h) hm

#print axioms segEvent_arrival_certificate
#print axioms lowerEvents_multiBox_le
end KpzJumpAudit.FiniteLPP
