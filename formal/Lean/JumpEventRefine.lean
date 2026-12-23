import JumpLateChange
import JumpMarkedGridFinite

noncomputable section
open Classical MeasureTheory Set LPP
namespace KpzJumpAudit.FiniteLPP

variable {a b Bm : ℝ}

private theorem event_subdivision (M : ℕ) (hM : 0 < M)
    (x y : Icc a b) (hxy : x ≤ y) :
    ∃ w : ℕ → Icc a b, Monotone w ∧ w 0 = x ∧ w M = y ∧
      ∀ j < M, (w (j+1) : ℝ) - w j ≤ (b-a) / M := by
  let v := fun j : ℕ => (x:ℝ) + ((y:ℝ) - x) * (min j M : ℕ) / (M:ℝ)
  have hm : 0 < (M:ℝ) := by exact_mod_cast hM
  have hv : Monotone v := by
    intro i j hij
    exact add_le_add le_rfl (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (min_le_min_right M hij))
        (sub_nonneg.mpr hxy)) hm.le)
  have hx : v 0 = (x:ℝ) := by simp [v]
  have hy : v M = (y:ℝ) := by
    simp only [v, min_self]
    field_simp
    ring
  have hmem (j : ℕ) : v j ∈ Icc a b := by
    constructor
    · exact x.property.1.trans (hx ▸ hv (Nat.zero_le j))
    · have hu : v j = v (min j M) := by simp [v]
      rw [hu]
      exact (hv (min_le_right j M)).trans (hy ▸ y.property.2)
  refine ⟨fun j => ⟨v j, hmem j⟩, fun _ _ h => hv h, Subtype.ext hx, Subtype.ext hy, ?_⟩
  intro j hj
  change v (j+1) - v j ≤ _
  simp only [v, Nat.min_eq_left hj.le, Nat.min_eq_left hj]
  push_cast
  field_simp
  linarith [x.property.1, y.property.2]

variable (f : ∀ d : Icc a b, UniformTilt Bm d)

/-- A strict change of the endpoint increments forces a strict change
at one step of any connecting chain. This argument is pointwise in the
environment, including on exceptional samples for directional order. -/
private theorem event_subdivision_bound (H : Set Stationary.Environment)
    (w : ℕ → Icc a b) (M : ℕ) :
    (iid uniformWeights).real (H ∩ originChange (f (w 0)).B (f (w M)).B) ≤
      ∑ j ∈ Finset.range M, (iid uniformWeights).real
        (H ∩ originChange (f (w j)).B (f (w (j+1))).B) := by
  let E := fun j => H ∩ originChange (f (w j)).B (f (w (j+1))).B
  refine le_trans ?_ (measureReal_biUnion_finset_le (Finset.range M) E)
  refine measureReal_mono ?_ (measure_ne_top _ _)
  rintro ω ⟨hω, ho⟩
  let u := fun j => (f (w j)).profile 0 ω 0 - (f (w j)).profile 0 ω (-1)
  have hlt (i j : ℕ) :
      ω ∈ originChange (f (w i)).B (f (w j)).B ↔ u i < u j := by
    simp only [originChange, mem_ofPred_eq, actualPairDifference, u, UniformTilt.profile]
    constructor <;> intro h <;> linarith
  by_contra hn
  have hu (j : ℕ) (hj : j ≤ M) : u j ≤ u 0 := by
    induction j with
    | zero => exact le_rfl
    | succ j ih =>
      refine le_trans (le_of_not_gt fun h => ?_) (ih (by omega))
      exact hn (mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨Finset.mem_range.mpr hj, hω, (hlt _ _).mpr h⟩⟩)
  exact (hlt 0 M |>.mp ho).not_ge (hu M le_rfl)

/-- Subdivide every original cell into the same number of cells. Even
when several original endpoints coincide the new cells are ordered, and
all intersections are taken on the same sample. -/
theorem event_change_refine (n : ℕ) (z : ℕ → Icc a b) (hz : Monotone z)
    (H : Set Stationary.Environment) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (M : ℕ) (lo hi : Fin n × Fin M → Icc a b),
      (∀ j, lo j ≤ hi j) ∧
      (∀ i j, i ≠ j → hi i ≤ lo j ∨ hi j ≤ lo i) ∧
      (∀ j, (hi j:ℝ) - lo j ≤ δ) ∧
      (∑ j ∈ Finset.range n, (iid uniformWeights).real
        (H ∩ originChange (f (z j)).B (f (z (j+1))).B)) ≤
      ∑ p, (iid uniformWeights).real
        (H ∩ originChange (f (lo p)).B (f (hi p)).B) := by
  obtain ⟨M, hM⟩ := exists_nat_gt ((b-a)/δ)
  have hab : a ≤ b := (z 0).property.1.trans (z 0).property.2
  have hm : 0 < (M:ℝ) := lt_of_le_of_lt (div_nonneg (sub_nonneg.mpr hab) hδ.le) hM
  have hm' : 0 < M := by exact_mod_cast hm
  have hmesh : (b-a)/(M:ℝ) ≤ δ :=
    (div_le_iff₀ hm).mpr (by rw [mul_comm]; exact ((div_lt_iff₀ hδ).mp hM).le)
  choose w hw h0 h1 hstep using
    fun i : ℕ => event_subdivision M hm' (z i) (z (i+1)) (hz (Nat.le_succ i))
  let lo := fun p : Fin n × Fin M => w p.1 p.2
  let hi := fun p : Fin n × Fin M => w p.1 (p.2 + 1 : ℕ)
  have hcross (p q : Fin n × Fin M) (hne : p.1 < q.1) : hi p ≤ lo q := by
    calc
      hi p ≤ w p.1 M := hw _ p.2.isLt
      _ = z (p.1 + 1 : ℕ) := h1 _
      _ ≤ z q.1 := hz (show (p.1:ℕ) + 1 ≤ q.1 from hne)
      _ = w q.1 0 := (h0 _).symm
      _ ≤ lo q := hw _ (Nat.zero_le _)
  refine ⟨M, lo, hi, fun p => hw _ (Nat.le_succ _), ?_, fun p =>
    (hstep _ _ p.2.isLt).trans hmesh, ?_⟩
  · rintro ⟨i,j⟩ ⟨i',j'⟩ hne
    rcases lt_trichotomy i i' with h|rfl|h
    · exact .inl (hcross _ _ h)
    · rcases lt_trichotomy j j' with h|rfl|h
      · exact .inl (hw _ (show (j:ℕ) + 1 ≤ j' from h))
      · exact False.elim (hne rfl)
      · exact .inr (hw _ (show (j':ℕ) + 1 ≤ j from h))
    · exact .inr (hcross _ _ h)
  · rw [Fintype.sum_prod_type, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_le_sum fun i _ => ?_
    let rate := fun j => (iid uniformWeights).real
      (H ∩ originChange (f (w i j)).B (f (w i (j+1))).B)
    have h := event_subdivision_bound f H (w i) M
    rw [h0, h1] at h
    exact h.trans_eq (Fin.sum_univ_eq_sum_range rate M).symm

/-- At each fixed age the disjoint intervals have almost surely
disjoint origin births. All these births are witnessed by pairs in the
single finite set of endpoints. -/
theorem event_disjoint_survival (hab : a ≤ b) (hBm : 0 < Bm) :
    ∃ C : ℝ, 0 < C ∧ ∀ {J : Type} [Fintype J] (lo hi : J → Icc a b),
      (∀ j, lo j ≤ hi j) →
      (∀ i j, i ≠ j → hi i ≤ lo j ∨ hi j ≤ lo i) → ∀ k : ℕ,
      (∑ j, (iid uniformWeights).real (actualBirthSurvival (f (lo j)).B (f (hi j)).B k)) ≤
        C * ((k:ℝ)+1)^(-(5:ℝ)/4) := by
  obtain ⟨C, hC, hpow⟩ := markedSurvival_finite_power f hab hBm
  refine ⟨C, hC, ?_⟩
  intro J _ lo hi hord hdis k
  let S := Finset.univ.image lo ∪ Finset.univ.image hi
  let E := fun j => actualBirthSurvival (f (lo j)).B (f (hi j)).B k
  have hd (i j : J) (h : hi i ≤ lo j) : AEDisjoint (iid uniformWeights) (E i) (E j) :=
    ordered_surviving_births_disjoint (lo i) (hi i) (lo j) (hi j)
      (hord i) h (hord j) _ _ _ _ (f _).buse (f _).buse (f _).buse (f _).buse k k
  have hp : (↑(Finset.univ : Finset J) : Set J).Pairwise
      (Function.onFun (AEDisjoint (iid uniformWeights)) E) := by
    intro i _ j _ hij
    rcases hdis i j hij with h|h
    · exact hd i j h
    · exact (hd j i h).symm
  have hm (j : J) (_ : j ∈ Finset.univ) : NullMeasurableSet (E j) (iid uniformWeights) :=
    (actualBirthSurvival_measurable _ _ (f (lo j)).rep.1 (f (hi j)).rep.1 k).nullMeasurableSet
  refine (measureReal_biUnion_finset₀ hp hm).symm.trans_le
    (le_trans (measureReal_mono ?_ (measure_ne_top _ _)) (hpow S k))
  refine iUnion_subset fun j => iUnion_subset fun _ => ?_
  intro ω hω
  rcases (hord j).lt_or_eq with h|h
  · exact ⟨lo j, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)),
      hi j, Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)), h, hω⟩
  · unfold E at hω
    rw [h] at hω
    obtain ⟨_, _, _, hb⟩ := (actualBirthSurvival_trace _ _ _ _).mp hω
    exact (hb rfl).elim

theorem event_late_bound (hab : a ≤ b) (hBm : 0 < Bm) :
    ∃ C : ℝ, 0 < C ∧ ∀ {J : Type} [Fintype J] (lo hi : J → Icc a b),
      (∀ j, lo j ≤ hi j) →
      (∀ i j, i ≠ j → hi i ≤ lo j ∨ hi j ≤ lo i) → ∀ n : ℕ, 0 < n →
      (∑ j, (iid uniformWeights).real (lateChange (f (lo j)).B (f (hi j)).B n)) ≤
        C * (n:ℝ)^(-(1:ℝ)/4) := by
  obtain ⟨C, hC, hpow⟩ := event_disjoint_survival f hab hBm
  refine ⟨4*C, by positivity, ?_⟩
  intro J _ lo hi hord hdis n hn
  let F := fun j k => (iid uniformWeights).real (actualBirthSurvival (f (lo j)).B (f (hi j)).B k)
  have hF (j : J) : Summable (F j) :=
    (uniform_separation_identity _ _ (hord j) _ _ (f (lo j)).buse (f (hi j)).buse).1
  calc
    _ = ∑ j, ∑' k, F j (k+n) := Finset.sum_congr rfl fun j _ =>
      lateChange_rate (f (lo j)) (f (hi j)) (hord j) n
    _ = ∑' k, ∑ j, F j (k+n) :=
      (Summable.tsum_finsetSum (fun j _ => (summable_nat_add_iff n).mpr (hF j))).symm
    _ ≤ _ := birth_power_tail (fun k => ∑ j, F j k) (summable_sum (fun j _ => hF j)) C hC
      (hpow lo hi hord hdis) n hn

#print axioms event_change_refine
#print axioms event_disjoint_survival
#print axioms event_late_bound
end KpzJumpAudit.FiniteLPP
