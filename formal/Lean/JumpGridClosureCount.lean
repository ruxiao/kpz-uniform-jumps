import JumpGridClosure
import JumpRightLimitStep

noncomputable section
open Classical MeasureTheory Set Filter Topology
open scoped ENNReal
namespace KpzJumpAudit

/-- The number of detected changes along a deterministic finite grid. -/
def gridChanges {a b : ℝ} (n : ℕ) (z : ℕ → Icc a b) (f : ℝ → ℝ) : ℕ :=
  ((Finset.range n).filter fun i => f (z i) ≠ f (z (i+1))).card

/-- The sampled points eventually contain every rational in the interval
as well as both endpoints. -/
structure DenseJumpGrid (a b : ℝ) where
  len : ℕ → ℕ
  z : ℕ → ℕ → Icc a b
  mono : ∀ n, Monotone (z n)
  hits : ∀ x ∈ Icc a b, x = a ∨ x = b ∨ x ∈ Set.range (fun q : ℚ => (q:ℝ)) →
    ∀ᶠ n in atTop, ∃ j ≤ len n, (z n j : ℝ) = x

theorem denseJumpGrid_nonempty {a b : ℝ} (hab : a ≤ b) : Nonempty (DenseJumpGrid a b) := by
  let s := Icc a b ∩ insert a (insert b (Set.range fun q : ℚ => (q:ℝ)))
  have hc : s.Countable := (((Set.countable_range _).insert b).insert a).mono (Set.inter_subset_right)
  obtain ⟨w, hw⟩ := hc.exists_eq_range ⟨a, ⟨le_rfl, hab⟩, Or.inl rfl⟩
  have hw' (j : ℕ) : w j ∈ Icc a b := (hw.symm.subset (Set.mem_range_self j)).1
  let : DecidableEq (Icc a b) := LinearOrder.toDecidableEq
  let W := fun j => (⟨w j, hw' j⟩ : Icc a b)
  let T := fun n => (Finset.range (n+1)).image W
  have hn (n : ℕ) : (T n).Nonempty :=
    Finset.Nonempty.image (f := W) ⟨n, Finset.mem_range.mpr (Nat.lt_succ_self _)⟩
  choose z hm hs using fun n => grid_sorted_cover (T n) (hn n)
  refine ⟨⟨fun n => (T n).card, z, hm, ?_⟩⟩
  intro x hx hx'
  obtain ⟨j, rfl⟩ := hw.subset ⟨hx, hx'⟩
  filter_upwards [eventually_ge_atTop j] with n h
  obtain ⟨i, hi, hi'⟩ := Finset.mem_image.mp (hs n
    (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le h), rfl⟩))
  exact ⟨i, Nat.le_of_lt_succ (Finset.mem_range.mp hi), congrArg Subtype.val hi'⟩

variable {a b : ℝ} {f : ℝ → ℝ}

/-- A detected change must cross a true jump, including at the right
endpoint. This works for nonmonotone step functions as well. -/
theorem LocalJumpStep.exists_jump (hf : LocalJumpStep f) {p q : ℝ} (hpq : p ≤ q)
    (h : f p ≠ f q) : ∃ x ∈ Ioc p q, ¬ContinuousAt f x := by
  by_contra! hc
  have hcont : ContinuousOn f (Icc p q) := by
    intro x hx
    rcases hx.1.eq_or_lt with he | he
    · subst x
      exact (hf.right_cont _).mono Icc_subset_Ici_self
    · exact (hc x ⟨he, hx.2⟩).continuousWithinAt
  have hi := (isPreconnected_Icc.image f hcont).ordConnected
  have h₁ : f p ∈ f '' Icc p q := ⟨p, ⟨le_rfl, hpq⟩, rfl⟩
  have h₂ : f q ∈ f '' Icc p q := ⟨q, ⟨hpq, le_rfl⟩, rfl⟩
  rcases lt_or_gt_of_ne h with hlt | hlt
  · exact (Icc_infinite hlt).not_finite ((hf.finite p q).subset (hi.out h₁ h₂))
  · exact (Icc_infinite hlt).not_finite ((hf.finite p q).subset (hi.out h₂ h₁))

/-- Each jump can be isolated by two deterministic mesh points. The index
from which the mesh contains the two points may depend on the sample. -/
theorem LocalJumpStep.isolate_jump (hf : LocalJumpStep f) {x : ℝ}
    (hx : x ∈ jumpPoints f a b) (hax : a < x) (G : DenseJumpGrid a b) :
    ∀ᶠ n in atTop, ∃ i ≤ G.len n, ∃ j ≤ G.len n,
      i < j ∧ f (G.z n i) ≠ f (G.z n j) ∧
      ∀ y ∈ jumpPoints f a b, y ∈ Ioc (G.z n i : ℝ) (G.z n j) → y = x := by
  let U := (jumpPoints f a b \ {x})ᶜ
  have hU : U ∈ 𝓝 x := (hf.jumps a b).sdiff.isClosed.isOpen_compl.mem_nhds (by simp)
  obtain ⟨c, hc⟩ := hf.left x
  have hne : c ≠ f x := by
    intro he
    apply hx.2
    rw [continuousAt_iff_continuous_left_right, ← continuousWithinAt_Iio_iff_Iic]
    exact ⟨tendsto_const_nhds.congr' (hc.mono fun _ h => (h.trans he).symm), hf.right_cont x⟩
  obtain ⟨A, hA, ha⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hc
  obtain ⟨B, hB, hb⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (hf.right x)
  obtain ⟨l, r, hlr, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (inter_mem hU (inter_mem hA hB))
  obtain ⟨p, hp, hpx⟩ := exists_rat_btwn (max_lt hax hlr.1)
  obtain ⟨hap, hlp⟩ := max_lt_iff.mp hp
  have hfp : f p = c := ha ⟨(hsub ⟨hlp, hpx.trans hlr.2⟩).2.1, hpx⟩
  have hP := G.hits p ⟨hap.le, hpx.le.trans hx.1.2⟩ (Or.inr (Or.inr ⟨p, rfl⟩))
  have hQ : ∃ q ∈ Icc a b, x ≤ q ∧ q < r ∧
      ∀ᶠ n in atTop, ∃ j ≤ G.len n, (G.z n j : ℝ) = q := by
    rcases hx.1.2.eq_or_lt with h | h
    · exact ⟨x, hx.1, le_rfl, hlr.2, G.hits x hx.1 (Or.inr (Or.inl h))⟩
    obtain ⟨q, hq, hq'⟩ := exists_rat_btwn (lt_min h hlr.2)
    have hqI : (q:ℝ) ∈ Icc a b := ⟨hax.le.trans hq.le, (lt_min_iff.mp hq').1.le⟩
    exact ⟨q, hqI, hq.le, (lt_min_iff.mp hq').2, G.hits _ hqI (Or.inr (Or.inr ⟨q, rfl⟩))⟩
  obtain ⟨q, _, hxq, hqr, hQ⟩ := hQ
  have hfq : f q = f x := hb ⟨(hsub ⟨hlr.1.trans_le hxq, hqr⟩).2.2, hxq⟩
  filter_upwards [hP, hQ] with n hp' hq'
  obtain ⟨i, hi, hi'⟩ := hp'
  obtain ⟨j, hj, hj'⟩ := hq'
  refine ⟨i, hi, j, hj, ?_, ?_, ?_⟩
  · by_contra! hji
    have hle : (G.z n j : ℝ) ≤ G.z n i := G.mono n hji
    rw [hi', hj'] at hle
    exact hpx.not_ge (hxq.trans hle)
  · rw [hi', hj', hfp, hfq]
    exact hne
  · rw [hi', hj']
    intro y hy hy'
    by_contra h
    exact (hsub (Ioc_subset_Ioo hlp.le hqr hy')).1 ⟨hy, h⟩

private theorem change_between (u : ℕ → ℝ) {i j : ℕ} (hij : i ≤ j) (h : u i ≠ u j) :
    ∃ k, i ≤ k ∧ k < j ∧ u k ≠ u (k+1) := by
  by_contra! h'
  apply h
  clear h
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ j hj ih =>
    exact (ih fun k hi hk => h' k hi (by omega)).trans (h' j hj (Nat.lt_succ_self _))

/-- On each locally finite step path, sufficiently fine levels detect
exactly the jumps in (a,b]. Neither monotonicity of the path nor a
uniform deterministic detection threshold is needed. -/
theorem LocalJumpStep.eventually_gridChanges (hf : LocalJumpStep f) (G : DenseJumpGrid a b) :
    ∀ᶠ n in atTop, gridChanges (G.len n) (G.z n) f = (jumpPoints f a b \ {a}).ncard := by
  let S := jumpPoints f a b \ {a}
  have hs : S.Finite := (hf.jumps a b).sdiff
  have hsep : ∀ᶠ n in atTop, ∀ x ∈ S, ∃ i ≤ G.len n, ∃ j ≤ G.len n,
      i < j ∧ f (G.z n i) ≠ f (G.z n j) ∧
      ∀ y ∈ jumpPoints f a b, y ∈ Ioc (G.z n i : ℝ) (G.z n j) → y = x :=
    hs.eventually_all.mpr fun x hx =>
      hf.isolate_jump hx.1 (hx.1.1.1.lt_of_ne (Ne.symm hx.2)) G
  filter_upwards [hsep] with n h
  let z : ℕ → ℝ := fun j => G.z n j
  have hz : Monotone z := fun _ _ hij => G.mono n hij
  let I := (Finset.range (G.len n)).filter (fun k => f (z k) ≠ f (z (k+1)))
  have hw (k : ℕ) (hk : k ∈ I) : ∃ x ∈ Ioc (z k) (z (k+1)), x ∈ S := by
    obtain ⟨x, hx, hn⟩ := hf.exists_jump (hz (Nat.le_succ k)) (Finset.mem_filter.mp hk).2
    have hax := (G.z n k).2.1.trans_lt hx.1
    exact ⟨x, hx, ⟨⟨hax.le, hx.2.trans (G.z n (k+1)).2.2⟩, hn⟩, hax.ne'⟩
  choose w hw₁ hw₂ using hw
  change I.card = S.ncard
  rw [Set.ncard_eq_toFinset_card S hs]
  refine Finset.card_bij w (fun k hk => hs.mem_toFinset.mpr (hw₂ k hk)) ?_ ?_
  · have ho (i j : ℕ) (hi : i ∈ I) (hj : j ∈ I) (hij : i < j) : w i hi < w j hj :=
      ((hw₁ i hi).2.trans (hz hij)).trans_lt (hw₁ j hj).1
    intro i hi j hj he
    exact le_antisymm (le_of_not_gt fun hji => (ho j i hj hi hji).ne he.symm)
      (le_of_not_gt fun hij => (ho i j hi hj hij).ne he)
  · intro x hx
    obtain ⟨i, _, j, hj, hij, hne, hu⟩ := h x (hs.mem_toFinset.mp hx)
    obtain ⟨k, hik, hkj, hk⟩ := change_between (fun k => f (z k)) hij.le hne
    have hki : k ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hkj.trans_le hj), hk⟩
    exact ⟨k, hki, hu _ (hw₂ k hki).1
      ⟨(hz hik).trans_lt (hw₁ k hki).1, (hw₁ k hki).2.trans (hz hkj)⟩⟩

theorem LocalJumpStep.eventually_gridChanges_closed (hf : LocalJumpStep f)
    (ha : ContinuousAt f a) (G : DenseJumpGrid a b) :
    ∀ᶠ n in atTop, gridChanges (G.len n) (G.z n) f = (jumpPoints f a b).ncard := by
  have he : jumpPoints f a b \ {a} = jumpPoints f a b := by
    ext x
    exact ⟨fun h => h.1, fun h => ⟨h, fun he => h.2 ((show x = a from he).symm ▸ ha)⟩⟩
  simpa only [he] using hf.eventually_gridChanges G

#print axioms denseJumpGrid_nonempty
#print axioms LocalJumpStep.eventually_gridChanges
#print axioms LocalJumpStep.eventually_gridChanges_closed
end KpzJumpAudit
