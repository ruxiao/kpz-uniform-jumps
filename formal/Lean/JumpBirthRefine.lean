import JumpBirthLocal

noncomputable section
open Classical MeasureTheory Set LPP
namespace KpzJumpAudit.FiniteLPP

variable {a b Bm : ℝ}

private theorem birth_subdivision (M : ℕ) (hM : 0 < M)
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

/-- Subdivide every original cell into the same number of cells. Even
when several original endpoints coincide the new cells are ordered, and
all survival probabilities are taken for the original family. -/
theorem birth_grid_refine (n : ℕ) (z : ℕ → Icc a b) (hz : Monotone z)
    (k : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (M : ℕ) (lo hi : Fin n × Fin M → Icc a b),
      (∀ j, lo j ≤ hi j) ∧
      (∀ i j, i ≠ j → hi i ≤ lo j ∨ hi j ≤ lo i) ∧
      (∀ j, (hi j:ℝ) - lo j ≤ δ) ∧
      (∑ j ∈ Finset.range n, (iid uniformWeights).real
        (actualBirthSurvival (f (z j)).B (f (z (j+1))).B k)) ≤
      ∑ p, (iid uniformWeights).real
        (actualBirthSurvival (f (lo p)).B (f (hi p)).B k) := by
  obtain ⟨M, hM⟩ := exists_nat_gt ((b-a)/δ)
  have hab : a ≤ b := (z 0).property.1.trans (z 0).property.2
  have hm : 0 < (M:ℝ) := lt_of_le_of_lt (div_nonneg (sub_nonneg.mpr hab) hδ.le) hM
  have hm' : 0 < M := by exact_mod_cast hm
  have hmesh : (b-a)/(M:ℝ) ≤ δ :=
    (div_le_iff₀ hm).mpr (by rw [mul_comm]; exact ((div_lt_iff₀ hδ).mp hM).le)
  choose w hw h0 h1 hstep using
    fun i : ℕ => birth_subdivision M hm' (z i) (z (i+1)) (hz (Nat.le_succ i))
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
      (actualBirthSurvival (f (w i j)).B (f (w i (j+1))).B k)
    have h := actual_birth_refinement_probability (fun j => (w i j : ℝ))
      (fun j => (f (w i j)).B) (fun _ _ h => hw _ h)
      (fun j => (f (w i j)).buse) M k hm'
    rw [h0, h1] at h
    exact h.trans_eq (Fin.sum_univ_eq_sum_range rate M).symm

/-- Even before using the scale estimates, at most one grid interval
can be born at the origin. This covers ages zero and one. -/
theorem birth_grid_le_one (n : ℕ) (z : ℕ → Icc a b) (hz : Monotone z) (k : ℕ) :
    (∑ j ∈ Finset.range n, (iid uniformWeights).real
      (actualBirthSurvival (f (z j)).B (f (z (j+1))).B k)) ≤ 1 := by
  let E := fun j => actualBirthSurvival (f (z j)).B (f (z (j+1))).B k
  have hd (i j : ℕ) (h : i < j) : AEDisjoint (iid uniformWeights) (E i) (E j) :=
    ordered_surviving_births_disjoint (z i) (z (i+1)) (z j) (z (j+1))
      (hz (Nat.le_succ _)) (hz (show i+1 ≤ j from h)) (hz (Nat.le_succ _))
      _ _ _ _ (f _).buse (f _).buse (f _).buse (f _).buse k k
  have hp : ((Finset.range n : Finset ℕ) : Set ℕ).Pairwise
      (Function.onFun (AEDisjoint (iid uniformWeights)) E) := by
    intro i _ j _ hij
    rcases lt_or_gt_of_ne hij with hij|hij
    · exact hd i j hij
    · exact (hd j i hij).symm
  have hm (i : ℕ) (_ : i ∈ Finset.range n) : NullMeasurableSet (E i) (iid uniformWeights) :=
    (actualBirthSurvival_measurable _ _ (f (z i)).rep.1 (f (z (i+1))).rep.1 k).nullMeasurableSet
  exact (measureReal_biUnion_finset₀ hp hm).symm.trans_le measureReal_le_one

#print axioms birth_grid_refine
#print axioms birth_grid_le_one
end KpzJumpAudit.FiniteLPP
