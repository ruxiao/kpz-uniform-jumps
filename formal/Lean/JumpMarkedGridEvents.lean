import JumpUniformBirthBound

noncomputable section
open Classical MeasureTheory Set Filter Topology LPP
namespace KpzJumpAudit.FiniteLPP

variable {a b Bm : ℝ} (f : ∀ d : Icc a b, UniformTilt Bm d)

/-- A surviving birth witnessed by any two distinct slopes of the mesh.
Using every ordered pair makes inclusion under refinement literal. -/
def markedSurvival (S : Set (Icc a b)) (k : ℕ) : Set Stationary.Environment :=
  {ω | ∃ d ∈ S, ∃ e ∈ S, d < e ∧ ω ∈ actualBirthSurvival (f d).B (f e).B k}

theorem markedSurvival_mono {S T : Set (Icc a b)} (h : S ⊆ T) (k : ℕ) :
    markedSurvival f S k ⊆ markedSurvival f T k := by
  rintro ω ⟨d, hd, e, he, hde, hw⟩
  exact ⟨d, h hd, e, h he, hde, hw⟩

theorem markedSurvival_antitone (S : Set (Icc a b)) :
    Antitone (markedSurvival f S) := by
  rintro i j hij ω ⟨d, hd, e, he, hde, hw⟩
  exact ⟨d, hd, e, he, hde, actualBirthAt_truncate (f d).B (f e).B j i hij 0 0 hw⟩

theorem markedSurvival_measurable {S : Set (Icc a b)} (hS : S.Countable) (k : ℕ) :
    MeasurableSet (markedSurvival f S k) := by
  have heq : markedSurvival f S k =
      ⋃ d ∈ S, ⋃ e ∈ S, ⋃ (_ : d < e), actualBirthSurvival (f d).B (f e).B k := by
    ext ω
    simp only [markedSurvival, mem_ofPred_eq, mem_iUnion, exists_prop]
  rw [heq]
  exact MeasurableSet.biUnion hS fun d _ => MeasurableSet.biUnion hS fun e _ =>
    MeasurableSet.iUnion fun _ => actualBirthSurvival_measurable _ _ (f d).rep.1 (f e).rep.1 k

theorem markedSurvival_iUnion {S : ℕ → Set (Icc a b)} (hS : Monotone S) (k : ℕ) :
    markedSurvival f (⋃ n, S n) k = ⋃ n, markedSurvival f (S n) k := by
  refine Subset.antisymm ?_ (iUnion_subset fun n => markedSurvival_mono f (subset_iUnion S n) k)
  rintro ω ⟨d, hd, e, he, hde, hw⟩
  obtain ⟨i, hi⟩ := mem_iUnion.mp hd
  obtain ⟨j, hj⟩ := mem_iUnion.mp he
  exact mem_iUnion.mpr ⟨max i j, d, hS (le_max_left _ _) hi, e, hS (le_max_right _ _) hj, hde, hw⟩

theorem markedSurvival_prob_tendsto {S : ℕ → Set (Icc a b)} (hS : Monotone S) (k : ℕ) :
    Tendsto (fun n => (iid uniformWeights).real (markedSurvival f (S n) k)) atTop
      (𝓝 ((iid uniformWeights).real (markedSurvival f (⋃ n, S n) k))) := by
  rw [markedSurvival_iUnion f hS]
  have hm : Monotone (fun n => markedSurvival f (S n) k) :=
    fun _ _ h => markedSurvival_mono f (hS h) k
  exact (ENNReal.tendsto_toReal (measure_ne_top (iid uniformWeights) _)).comp
    (tendsto_measure_iUnion_atTop hm)

private theorem marked_self_empty (d : Icc a b) (k : ℕ) {ω : Stationary.Environment}
    (h : ω ∈ actualBirthSurvival (f d).B (f d).B k) : False := by
  obtain ⟨_, _, _, hb⟩ := (actualBirthSurvival_trace _ _ _ _).mp h
  exact hb rfl

/-- On a finite sorted mesh the event witnessed by arbitrary pairs
coincides almost surely with the union over adjacent pairs. -/
theorem markedSurvival_image_ae (n : ℕ) (z : ℕ → Icc a b) (hz : Monotone z) (k : ℕ) :
    markedSurvival f ((Finset.range (n+1)).image z) k =ᵐ[iid uniformWeights]
      ⋃ i ∈ Finset.range n, actualBirthSurvival (f (z i)).B (f (z (i+1))).B k := by
  let E := fun i j => actualBirthSurvival (f (z i)).B (f (z j)).B k
  have hpair (i j : ℕ) : ∀ᵐ ω ∂iid uniformWeights,
      i < j → ω ∈ E i j → ∃ l < j, ω ∈ E l (l+1) := by
    by_cases hij : i < j
    · have h := actual_birth_refinement_union (fun t => (z (i+t):ℝ))
        (fun t => (f (z (i+t))).B) (fun _ _ ht => hz (Nat.add_le_add_left ht i))
        (fun t => (f (z (i+t))).buse) (j-i) k (by omega)
      rw [Nat.add_zero, Nat.add_sub_of_le hij.le] at h
      filter_upwards [h] with ω hw _ hω
      obtain ⟨t, ht, he⟩ := hw hω
      exact ⟨i+t, by omega, he⟩
    · exact ae_of_all _ fun _ h => (hij h).elim
  have hall : ∀ᵐ ω ∂iid uniformWeights, ∀ i j : ℕ,
      i < j → ω ∈ E i j → ∃ l < j, ω ∈ E l (l+1) :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr (hpair i)
  filter_upwards [hall] with ω hw
  constructor
  · rintro ⟨d, hd, e, he, hde, hh⟩
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨l, hl, hl'⟩ := hw i j (hz.reflect_lt hde) hh
    exact mem_iUnion.mpr ⟨l, mem_iUnion.mpr ⟨Finset.mem_range.mpr (by
      have := Finset.mem_range.mp hj
      omega), hl'⟩⟩
  · intro hh
    obtain ⟨i, hi⟩ := mem_iUnion.mp hh
    obtain ⟨hin, hi'⟩ := mem_iUnion.mp hi
    have hin' := Finset.mem_range.mp hin
    have hz' (j : ℕ) (hj : j ≤ n) : z j ∈ (Finset.range (n+1)).image z :=
      Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))
    rcases (hz (Nat.le_succ i)).lt_or_eq with h|h
    · exact ⟨z i, hz' i hin'.le, z (i+1), hz' _ hin', h, hi'⟩
    · rw [h] at hi'
      exact (marked_self_empty f _ k hi').elim

theorem markedSurvival_image_probability (n : ℕ) (z : ℕ → Icc a b) (hz : Monotone z) (k : ℕ) :
    (iid uniformWeights).real (markedSurvival f ((Finset.range (n+1)).image z) k) =
      ∑ j ∈ Finset.range n, (iid uniformWeights).real
        (actualBirthSurvival (f (z j)).B (f (z (j+1))).B k) := by
  rw [measureReal_congr (markedSurvival_image_ae f n z hz k)]
  let E := fun j => actualBirthSurvival (f (z j)).B (f (z (j+1))).B k
  have hd (i j : ℕ) (h : i < j) : AEDisjoint (iid uniformWeights) (E i) (E j) :=
    ordered_surviving_births_disjoint (z i) (z (i+1)) (z j) (z (j+1))
      (hz (Nat.le_succ _)) (hz (show i+1 ≤ j from h)) (hz (Nat.le_succ _))
      _ _ _ _ (f _).buse (f _).buse (f _).buse (f _).buse k k
  refine measureReal_biUnion_finset₀ ?_ ?_ (fun _ _ => measure_ne_top _ _)
  · intro i _ j _ hij
    rcases lt_or_gt_of_ne hij with hij|hij
    · exact hd i j hij
    · exact (hd j i hij).symm
  · exact fun j _ => (actualBirthSurvival_measurable _ _ (f (z j)).rep.1
      (f (z (j+1))).rep.1 k).nullMeasurableSet

/-- Sort without inserting any new tilt. Repeat the final entry forever. -/
theorem markedGrid_sorted {α : Type*} [LinearOrder α] (s : Finset α) (hs : s.Nonempty) :
    ∃ z : ℕ → α, Monotone z ∧ (Finset.range (s.card+1)).image z = s := by
  have hpos := Finset.card_pos.mpr hs
  let k : ℕ → Fin s.card := fun i => ⟨min i (s.card - 1), by omega⟩
  have hk : Monotone k := fun _ _ h => Fin.mk_le_mk.mpr (min_le_min h le_rfl)
  refine ⟨fun i => s.orderEmbOfFin rfl (k i), (s.orderEmbOfFin rfl).monotone.comp hk, ?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact s.orderEmbOfFin_mem _ _
  · intro hx
    have hmem : x ∈ Set.range (s.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]
      exact hx
    obtain ⟨i, rfl⟩ := hmem
    have hki : k i = i := Fin.ext (min_eq_left (by omega))
    exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), by rw [hki]⟩

#print axioms markedSurvival_antitone
#print axioms markedSurvival_measurable
#print axioms markedSurvival_prob_tendsto
#print axioms markedSurvival_image_probability
#print axioms markedGrid_sorted
end KpzJumpAudit.FiniteLPP
