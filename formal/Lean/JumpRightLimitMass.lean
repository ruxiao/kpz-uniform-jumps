import JumpGridClosureMeasurable

noncomputable section
open Classical MeasureTheory Set Filter Topology
open scoped ENNReal
namespace KpzJumpAudit

def jumpHeight (f : ℝ → ℝ) (d : ℝ) : ℝ := f d - Function.leftLim f d

namespace LocalJumpStep
variable {a b : ℝ} {f : ℝ → ℝ}

/-- Every value of a right-continuous step path on [a,b] is sampled
eventually by every dense grid, including the right endpoint. -/
theorem eventually_image_eq (hf : LocalJumpStep f) (G : DenseJumpGrid a b) :
    ∀ᶠ n in atTop,
      (↑((Finset.range (G.len n+1)).image (fun j => f (G.z n j))) : Set ℝ) = f '' Icc a b := by
  have hh : ∀ᶠ n in atTop, ∀ v ∈ f '' Icc a b,
      ∃ j ≤ G.len n, f (G.z n j) = v := by
    apply (hf.finite a b).eventually_all.mpr
    rintro _ ⟨x, hx, rfl⟩
    rcases hx.2.eq_or_lt with he | he
    · filter_upwards [G.hits x hx (Or.inr (Or.inl he))] with n hn
      obtain ⟨j, hj, heq⟩ := hn
      exact ⟨j, hj, congrArg f heq⟩
    have ht := (hf.right x).filter_mono (nhdsWithin_mono x Set.Ioi_subset_Ici_self)
    obtain ⟨u, hu, hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp ht
    obtain ⟨q, hq, hq'⟩ := exists_rat_btwn (lt_min he (show x < u from hu))
    obtain ⟨hqb, hqu⟩ := lt_min_iff.mp hq'
    have heq : f q = f x := hs ⟨hq, hqu⟩
    filter_upwards [G.hits q ⟨hx.1.trans hq.le, hqb.le⟩ (Or.inr (Or.inr ⟨q, rfl⟩))] with n hn
    obtain ⟨j, hj, hj'⟩ := hn
    exact ⟨j, hj, (congrArg f hj').trans heq⟩
  filter_upwards [hh] with n h
  ext v
  constructor
  · intro hv
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
    exact ⟨_, (G.z n j).2, rfl⟩
  · intro hv
    obtain ⟨j, hj, hj'⟩ := h v hv
    exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj), hj'⟩

/-- The distinct values are exactly one more than the strict interior
and right-endpoint jumps when the path is monotone. -/
theorem ncard_image_eq (hf : LocalJumpStep f) (ho : Monotone f) (hab : a ≤ b) :
    (f '' Icc a b).ncard = (jumpPoints f a b \ {a}).ncard + 1 := by
  obtain ⟨G⟩ := denseJumpGrid_nonempty hab
  obtain ⟨n, h₁, h₂⟩ := ((hf.eventually_image_eq G).and (hf.eventually_gridChanges G)).exists
  rw [← h₁, Set.ncard_coe_finset, ← h₂]
  exact grid_change_count (fun j => f (G.z n j)) (fun _ _ h => ho (G.mono n h)) _

theorem ncard_image_eq_count (hf : LocalJumpStep f) (ho : Monotone f) (hab : a ≤ b)
    (ha : ContinuousAt f a) :
    (f '' Icc a b).ncard = jumpCount f a b + 1 := by
  rw [hf.ncard_image_eq ho hab, hf.jumpCount_eq, Set.sdiff_singleton_eq_self
    (s := jumpPoints f a b) (a := a) (fun h => h.2 ha)]

private theorem sum_heights_finset (hf : LocalJumpStep f) (hab : a ≤ b) (s : Finset ℝ)
    (hs : ∀ x, x ∈ s ↔ x ∈ Ioc a b ∧ ¬ContinuousAt f x) :
    ∑ x ∈ s, jumpHeight f x = f b - f a := by
  induction s using Finset.strongInductionOn generalizing b with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with he | hne
    · have heq : f a = f b := by
        by_contra hn
        obtain ⟨x, hx, h⟩ := hf.exists_jump hab hn
        exact Finset.notMem_empty _ (he ▸ (hs x).mpr ⟨hx, h⟩)
      simp [he, heq]
    let x := s.max' hne
    have hx : x ∈ s := s.max'_mem hne
    obtain ⟨⟨hax, hxb⟩, _⟩ := (hs x).mp hx
    have hfx : f x = f b := by
      by_contra hn
      obtain ⟨y, hy, h⟩ := hf.exists_jump hxb hn
      exact hy.1.not_ge (s.le_max' y ((hs y).mpr ⟨⟨hax.trans hy.1, hy.2⟩, h⟩))
    have hall : ∀ᶠ t in 𝓝[<] x, ∀ y ∈ (↑(s.erase x) : Set ℝ), y < t := by
      refine (s.erase x).finite_toSet.eventually_all.mpr fun y hy => ?_
      obtain ⟨hyx, hy'⟩ := Finset.mem_erase.mp hy
      exact mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ((s.le_max' y hy').lt_of_ne hyx))
    obtain ⟨c, hc⟩ := hf.left x
    have hlim : Function.leftLim f x = c :=
      leftLim_eq_of_tendsto (tendsto_const_nhds.congr' (hc.mono fun _ h => h.symm))
    have hint : ∀ᶠ t in 𝓝[<] x, t ∈ Ioo a x := Ioo_mem_nhdsLT hax
    obtain ⟨t, ht, ht', ht''⟩ := (hint.and (hall.and hc)).exists
    have htset : ∀ y, y ∈ s.erase x ↔ y ∈ Ioc a t ∧ ¬ContinuousAt f y := by
      intro y
      constructor
      · intro hy
        obtain ⟨hy', hnc⟩ := (hs y).mp (Finset.mem_erase.mp hy).2
        exact ⟨⟨hy'.1, (ht' y hy).le⟩, hnc⟩
      · rintro ⟨⟨hay, hyt⟩, hnc⟩
        have hyx := hyt.trans_lt ht.2
        exact Finset.mem_erase.mpr ⟨hyx.ne, (hs y).mpr ⟨⟨hay, hyx.le.trans hxb⟩, hnc⟩⟩
    rw [← Finset.sum_erase_add _ _ hx, ih _ (Finset.erase_ssubset hx) ht.1.le htset,
      jumpHeight, hlim, ht'', hfx]
    ring

/-- Exact sum of signed jump heights, including for nonmonotone
fixed-endpoint Busemann differences. -/
theorem sum_heights (hf : LocalJumpStep f) (hab : a ≤ b) :
    ∑ᶠ x ∈ Ioc a b, jumpHeight f x = f b - f a := by
  let s := jumpPoints f a b \ {a}
  have hfin : s.Finite := (hf.jumps a b).sdiff
  have he (x : ℝ) : x ∈ hfin.toFinset ↔ x ∈ Ioc a b ∧ ¬ContinuousAt f x := by
    rw [hfin.mem_toFinset]
    exact ⟨fun h => ⟨⟨h.1.1.1.lt_of_ne (Ne.symm h.2), h.1.1.2⟩, h.1.2⟩,
      fun h => ⟨⟨Ioc_subset_Icc_self h.1, h.2⟩, h.1.1.ne'⟩⟩
  refine (finsum_mem_eq_sum_of_subset _ ?_ ?_).trans (hf.sum_heights_finset hab _ he)
  · rintro x ⟨hx, hn⟩
    exact (he x).mpr ⟨hx, fun h => hn (sub_eq_zero.mpr
      (h.continuousWithinAt (s := Iic x)).leftLim_eq.symm)⟩
  · exact fun x hx => ((he x).mp hx).1

#print axioms ncard_image_eq_count
#print axioms sum_heights
end LocalJumpStep
end KpzJumpAudit
