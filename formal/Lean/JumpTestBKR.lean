import JumpSegmentBoth

noncomputable section
open MeasureTheory Set LPP.Disjoint
namespace KpzJumpAudit.FiniteLPP

/-- A test is a finite union of segment-existence events: e.g. high
score, rightward displacement, leftward displacement. Its witness is
a single set of counted arrivals. -/
def segTest (N : ℕ) {J : Type*} (P : J → Segment N → Prop) (b d : ℝ)
    (H : J → ℝ) : Set (Site N → ℝᵒᵈ) := ⋃ j, segEvent N (P j) b d (H j)

theorem segTest_lower (N : ℕ) {J : Type*} (P : J → Segment N → Prop) (b d : ℝ)
    (H : J → ℝ) : IsLowerSet (segTest N P b d H) := by
  intro x y hxy hy
  obtain ⟨j,hj⟩ := mem_iUnion.mp hy
  exact mem_iUnion.mpr ⟨j,segEvent_lower (P j) b d (H j) hxy hj⟩

theorem segTest_measurable (N : ℕ) {J : Type*} [Countable J] (P : J → Segment N → Prop) (b d : ℝ)
    (H : J → ℝ) : MeasurableSet (segTest N P b d H) :=
  MeasurableSet.iUnion fun j => segEvent_measurable N (P j) b d (H j)

theorem segTest_arrival_certificate {N : ℕ} {J : Type*} (P : J → Segment N → Prop)
    (b d : ℝ) (H : J → ℝ) (x : Site N → ℝᵒᵈ) (j : J) (a : Segment N)
    (ha : P j a) (hs : H j≤Seg.score a x b d) :
    ∃ S : Finset (Site N), Witness (segTest N P b d H) x S ∧
      ∀ v∈S, Seg.startTime a<layer v ∧ layer v≤Seg.endTime a := by
  obtain ⟨S,hS,ht⟩ := segEvent_arrival_certificate (P j) b d (H j) x a ha hs
  exact ⟨S,Witness.mono hS (fun y hy => mem_iUnion.mpr ⟨j,hy⟩),ht⟩

/-- Disjoint time-arrival windows imply disjoint certificates even when
the actual endpoints and path witnesses were selected adaptively. -/
theorem disjoint_arrivals {N : ℕ} (a b : Segment N) (hab : Seg.endTime a≤Seg.startTime b)
    (S U : Finset (Site N))
    (hS : ∀ v∈S,Seg.startTime a<layer v ∧ layer v≤Seg.endTime a)
    (hU : ∀ v∈U,Seg.startTime b<layer v ∧ layer v≤Seg.endTime b) : Disjoint S U := by
  rw [Finset.disjoint_left]
  intro v hv hu
  have h1 := (hS v hv).2
  have h2 := (hU v hu).1
  omega

theorem listWitness_of_arrival_family {N : ℕ} (x : Site N → ℝᵒᵈ)
    (L : List (Set (Site N → ℝᵒᵈ) × Segment N))
    (horder : L.Pairwise (fun a b => Seg.endTime a.2≤Seg.startTime b.2))
    (hcert : ∀ a∈L, ∃ S : Finset (Site N), Witness a.1 x S ∧
      ∀ v∈S,Seg.startTime a.2<layer v ∧ layer v≤Seg.endTime a.2) :
    ∃ U : Finset (Site N), ListWitness x (L.map Prod.fst) U ∧
      ∀ v∈U, ∃ a∈L, Seg.startTime a.2<layer v ∧ layer v≤Seg.endTime a.2 := by
  induction L with
  | nil =>
    refine ⟨∅,by trivial,?_⟩
    simp
  | cons a L ih =>
    obtain ⟨h1,h2⟩ := List.pairwise_cons.mp horder
    obtain ⟨S,hS,htS⟩ := hcert a (by simp)
    obtain ⟨U,hU,htU⟩ := ih h2 (fun p hp => hcert p (by simp [hp]))
    have hdis : Disjoint S U := by
      rw [Finset.disjoint_left]
      intro v hv hu
      obtain ⟨c,hc,hc'⟩ := htU v hu
      have he := h1 c hc
      have ha' := htS v hv
      omega
    refine ⟨S∪U,?_,?_⟩
    · exact ⟨S,U,Finset.subset_union_left,Finset.subset_union_right,hdis,hS,hU⟩
    · intro v hv
      rcases Finset.mem_union.mp hv with hs | hu
      · exact ⟨a,by simp,htS v hs⟩
      · obtain ⟨c,hc,hh⟩ := htU v hu
        exact ⟨c,by simp [hc],hh⟩

theorem disjoint_segment_tests_multiBox {N : ℕ} (x : Site N → ℝᵒᵈ)
    (L : List (Set (Site N → ℝᵒᵈ) × Segment N))
    (horder : L.Pairwise (fun a b => Seg.endTime a.2≤Seg.startTime b.2))
    (hcert : ∀ a∈L, ∃ S : Finset (Site N), Witness a.1 x S ∧
      ∀ v∈S,Seg.startTime a.2<layer v ∧ layer v≤Seg.endTime a.2) :
    x∈multiBox (L.map Prod.fst) := by
  obtain ⟨U,hU,_⟩ := listWitness_of_arrival_family x L horder hcert
  exact ⟨U,hU⟩

theorem lowerEvents_multiBox_small {ι : Type*} [Fintype ι] (μ : ι → Measure ℝᵒᵈ)
    [∀ i, IsProbabilityMeasure (μ i)] (L : List (Set (ι → ℝᵒᵈ))) (p : ℝ) (hp : 0≤p)
    (hL : ∀ E∈L,IsLowerSet E) (hm : ∀ E∈L,MeasurableSet E)
    (hprob : ∀ E∈L,(Measure.infinitePi μ).real E≤p) :
    (Measure.infinitePi μ).real (multiBox L) ≤ p^L.length := by
  refine (lowerEvents_multiBox_le μ hL hm).trans ?_
  induction L with
  | nil => simp
  | cons E L ih =>
    simp only [List.map_cons,List.prod_cons,List.length_cons,pow_succ]
    have htail := ih (fun A ha => hL A (by simp [ha])) (fun A ha => hm A (by simp [ha]))
      (fun A ha => hprob A (by simp [ha]))
    rw [mul_comm (p^L.length) p]
    apply mul_le_mul (hprob E (by simp)) htail _ hp
    exact List.prod_nonneg (fun a ha => by obtain ⟨A,_,rfl⟩ := List.mem_map.mp ha; exact measureReal_nonneg)

#print axioms disjoint_segment_tests_multiBox
#print axioms lowerEvents_multiBox_small
end KpzJumpAudit.FiniteLPP
