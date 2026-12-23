import JumpFiniteLPP

noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace KpzJumpAudit
variable {ι α Ω J : Type*} [MeasurableSpace α]

/-- Measurable independent product events that read disjoint coordinates.
The fill values never matter because the event depends on its read set. -/
theorem product_events_independent (μ : ι → Measure α) [∀ i, IsProbabilityMeasure (μ i)]
    (a : α) (S T : Set ι) (hd : Disjoint S T)
    (A B : Set (ι → α)) (hmA : MeasurableSet A) (hmB : MeasurableSet B)
    (hA : ∀ x y, EqOn x y S → (x ∈ A ↔ y ∈ A))
    (hB : ∀ x y, EqOn x y T → (x ∈ B ↔ y ∈ B)) :
    (Measure.infinitePi μ).real (A ∩ B) =
      (Measure.infinitePi μ).real A * (Measure.infinitePi μ).real B := by
  classical
  let fill (U : Set ι) (z : U → α) (i : ι) := if hi : i ∈ U then z ⟨i,hi⟩ else a
  let read (U : Set ι) (x : ι → α) (i : U) := x i.val
  have hf (U : Set ι) : Measurable (fill U) := by
    refine Measurable.of_eval fun i => ?_
    unfold fill
    split
    · exact measurable_pi_apply _
    · exact measurable_const
  have hread (U : Set ι) (x : ι → α) : EqOn x (fill U (read U x)) U := by
    intro i hi
    simp [fill,read,hi]
  have eqA : A = read S ⁻¹' (fill S ⁻¹' A) := by
    ext x
    exact hA x _ (hread S x)
  have eqB : B = read T ⁻¹' (fill T ⁻¹' B) := by
    ext x
    exact hB x _ (hread T x)
  have hind : IndepFun (read S) (read T) (Measure.infinitePi μ) := by
    have hi : iIndepFun (fun (i : ι) (x : ι → α) => x i) (Measure.infinitePi μ) :=
      iIndepFun_infinitePi (P := μ) (X := fun _ x => x) (fun _ => measurable_id)
    exact hi.indepFun_set S T hd (fun _ => measurable_pi_apply _)
  have h := indepFun_iff_measure_inter_preimage_eq_mul.mp hind
    (fill S ⁻¹' A) (fill T ⁻¹' B) (hmA.preimage (hf S)) (hmB.preimage (hf T))
  rw [← eqA,← eqB] at h
  exact (congrArg ENNReal.toReal h).trans ENNReal.toReal_mul

variable [Fintype J] [LinearOrder J]

def firstEvent (E : J → Set Ω) (j : J) : Set Ω :=
  {x | x ∈ E j ∧ ∀ i < j, x ∉ E i}

theorem first_measurable [MeasurableSpace Ω] (E : J → Set Ω)
    (hm : ∀ j, MeasurableSet (E j)) (j : J) :
    MeasurableSet (firstEvent E j) := by
  have h : firstEvent E j = E j \ ⋃ i : {i : J // i < j}, E i.val := by
    ext x
    simp [firstEvent]
  rw [h]
  exact (hm j).diff (MeasurableSet.iUnion fun i => hm i.val)

theorem first_union (E : J → Set Ω) : (⋃ j, firstEvent E j) = ⋃ j, E j := by
  classical
  ext x
  simp only [mem_iUnion]
  constructor
  · rintro ⟨j,hj⟩
    exact ⟨j,hj.1⟩
  · rintro ⟨j,hj⟩
    let S := Finset.univ.filter fun i : J => x ∈ E i
    have hne : S.Nonempty := ⟨j,by simp [S,hj]⟩
    let i := S.min' hne
    have hi := Finset.min'_mem _ hne
    refine ⟨i, (Finset.mem_filter.mp hi).2,?_⟩
    intro k hk hEk
    have hkS : k ∈ S := by simp [S,hEk]
    exact (not_lt_of_ge (Finset.min'_le _ _ hkS)) hk

theorem first_disjoint (E : J → Set Ω) :
    Pairwise (fun j k => Disjoint (firstEvent E j) (firstEvent E k)) := by
  intro j k hjk
  rw [Set.disjoint_left]
  intro x hx hy
  rcases lt_or_gt_of_ne hjk with h | h
  · exact hy.2 j h hx.1
  · exact hx.2 k h hy.1

/-- Finite predictable first-choice lemma. The event E_i is tested in
increasing time order. Each continuation B_i reads only later independent
coordinates. No optional stopping theorem is assumed. -/
theorem first_choice_bound (μ : ι → Measure α)
    [∀ i, IsProbabilityMeasure (μ i)] (a : α)
    (time : ι → ℕ) (cut : J → ℕ) (hc : Monotone cut)
    (E B : J → Set (ι → α)) (C : Set (ι → α)) (p : ℝ)
    (hmE : ∀ j, MeasurableSet (E j)) (hmB : ∀ j, MeasurableSet (B j))
    (hE : ∀ j x y, EqOn x y {i | time i ≤ cut j} → (x ∈ E j ↔ y ∈ E j))
    (hB : ∀ j x y, EqOn x y {i | cut j < time i} → (x ∈ B j ↔ y ∈ B j))
    (hp : ∀ j, p ≤ (Measure.infinitePi μ).real (B j))
    (hC : ∀ j, firstEvent E j ∩ B j ⊆ C) :
    p * (Measure.infinitePi μ).real (⋃ j, E j) ≤ (Measure.infinitePi μ).real C := by
  let M := Measure.infinitePi μ
  let A := firstEvent E
  let F := fun j => A j ∩ B j
  have hdis : Pairwise (fun j k => Disjoint (F j) (F k)) := by
    intro j k hjk
    exact (first_disjoint E hjk).mono inter_subset_left inter_subset_left
  have hmA j : MeasurableSet (A j) := first_measurable E hmE j
  have hprod (j : J) : M.real (F j) = M.real (A j) * M.real (B j) := by
    have hd : Disjoint {i | time i ≤ cut j} {i | cut j < time i} := by
      rw [Set.disjoint_left]
      intro i h1 h2
      exact (not_lt_of_ge (show time i ≤ cut j from h1)) (show cut j < time i from h2)
    refine product_events_independent μ a _ _ hd _ _ (hmA j) (hmB j) ?_ (hB j)
    intro x y he
    have hij (i : J) (hi : i < j) : x ∈ E i ↔ y ∈ E i :=
      hE i x y fun v hv => he (hv.trans (hc hi.le))
    change (x ∈ E j ∧ ∀ i < j, x ∉ E i) ↔ (y ∈ E j ∧ ∀ i < j, y ∉ E i)
    exact and_congr (hE j x y he) (forall_congr' fun i => imp_congr_right fun hi => not_congr (hij i hi))
  have hsum : p * M.real (⋃ j, E j) ≤ M.real (⋃ j, F j) := by
    rw [← first_union E, measureReal_iUnion_fintype (first_disjoint E) hmA,
      measureReal_iUnion_fintype hdis (fun j => (hmA j).inter (hmB j)),Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [hprod]
    exact (mul_comm p _).le.trans (mul_le_mul_of_nonneg_left (hp j) measureReal_nonneg)
  exact hsum.trans (measureReal_mono (iUnion_subset hC))

#print axioms first_choice_bound
end KpzJumpAudit
