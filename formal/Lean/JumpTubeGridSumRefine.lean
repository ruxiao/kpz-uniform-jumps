import JumpEventGrid

set_option maxHeartbeats 1200000
noncomputable section
open Classical MeasureTheory Set LPP.Stationary
namespace KpzJumpAudit.FiniteLPP

variable {a b Bm : ℝ}

/-- Insert a finite ε/2-net into a given finite sample, then sort it.
If a new gap were longer than ε, the midpoint would see an additional
sample strictly between two adjacent points of the new grid. -/
theorem tubeGrid_refine (s : ℕ) (z : ℕ → Icc a b) (ε : ℝ) (hε : 0 < ε) :
    ∃ (t : ℕ) (w : ℕ → Icc a b), Monotone w ∧
      (∀ i < t, (w (i+1):ℝ) - w i ≤ ε) ∧ ∀ j ≤ s, ∃ i ≤ t, w i = z j := by
  let _ : DecidableEq (Icc a b) := LinearOrder.toDecidableEq
  obtain ⟨u,hu⟩ := (isCompact_univ : IsCompact (Set.univ : Set (Icc a b))).elim_finite_subcover
    (fun d : Icc a b => Metric.ball d (ε/2)) (fun _ => Metric.isOpen_ball)
    (fun d _ => mem_iUnion.mpr ⟨d, Metric.mem_ball_self (by positivity)⟩)
  let S := (Finset.range (s+1)).image z ∪ u
  have hs : S.Nonempty := ⟨z 0, Finset.mem_union_left _
    (Finset.mem_image.mpr ⟨0,Finset.mem_range.mpr (Nat.succ_pos _),rfl⟩)⟩
  obtain ⟨w, hw, hS⟩ := grid_sorted_cover S hs
  refine ⟨S.card, w, hw, ?_, ?_⟩
  · intro i _
    by_contra! h
    let d : Icc a b := ⟨((w i:ℝ)+w (i+1))/2,
      by constructor <;> linarith [(w i).property.1,(w (i+1)).property.2]⟩
    obtain ⟨y,hy,hd⟩ := mem_iUnion₂.mp (hu (Set.mem_univ d))
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt] at hd
    change - (ε/2) < ((w i:ℝ)+w (i+1))/2 - y ∧ ((w i:ℝ)+w (i+1))/2 - y < ε/2 at hd
    have hl : w i < y := show (w i:ℝ) < y by linarith
    have hr : y < w (i+1) := show (y:ℝ) < w (i+1) by linarith
    obtain ⟨n,_,rfl⟩ := Finset.mem_image.mp (hS (Finset.mem_union_right _ hy))
    rcases le_or_gt n i with hn|hn
    · exact (not_le.mpr hl) (hw hn)
    · exact (not_le.mpr hr) (hw hn)
  · intro j hj
    obtain ⟨i,hi,he⟩ := Finset.mem_image.mp (hS (Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr (Nat.lt_succ_of_le hj),rfl⟩)))
    exact ⟨i,Nat.le_of_lt_succ (Finset.mem_range.mp hi),he⟩

/-- The cardinality comparison on the two grids holds sample by sample
on a common full-measure set. In particular there is no threshold loss. -/
theorem tubeGrid_refine_count (F : UniformBusemannFamily) (x : LPP.Site)
    (s t : ℕ) (z w : ℕ → Icc a b) (hz : Monotone z) (hw : Monotone w)
    (hcover : ∀ j ≤ s, ∃ i ≤ t, w i = z j) :
    ∀ᵐ ω ∂LPP.iid LPP.uniformWeights,
      ((Finset.range s).filter fun j => F.J x (z j) ω ≠ F.J x (z (j+1)) ω).card ≤
      ((Finset.range t).filter fun i => F.J x (w i) ω ≠ F.J x (w (i+1)) ω).card := by
  have hmono (v : ℕ → Icc a b) (hv : Monotone v) :
      ∀ᵐ ω ∂LPP.iid LPP.uniformWeights, Monotone (fun i => F.J x (v i) ω) := by
    unfold Monotone
    exact ae_all_iff.mpr fun i => ae_all_iff.mpr fun j =>
      ae_all_iff.mpr fun hij => F.J_order x _ _ (hv hij)
  filter_upwards [hmono z hz,hmono w hw] with ω hoz how
  apply Nat.le_of_add_le_add_right (b := 1)
  rw [← grid_change_count _ hoz, ← grid_change_count _ how]
  apply Finset.card_le_card
  intro y hy
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨i,hi,h⟩ := hcover j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
  exact Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (Nat.lt_succ_of_le hi),by rw [h]⟩

/-- Translation covariance is used simultaneously for all adjacent
comparisons. Each probability is therefore for a single common array. -/
theorem tubeGrid_move_origin (F : UniformBusemannFamily)
    (f : ∀ d : Icc a b, UniformTilt Bm d) (x : LPP.Site)
    (t : ℕ) (w : ℕ → Icc a b) (hw : Monotone w) (T : ℝ) :
    (LPP.iid LPP.uniformWeights).real {ω | T ≤
      (((Finset.range t).filter fun i => F.J x (w i) ω ≠ F.J x (w (i+1)) ω).card : ℝ)} =
    (LPP.iid LPP.uniformWeights).real {ω | T ≤
      ((Finset.univ.filter fun i : Fin t => ω ∈ originChange (f (w i)).B (f (w (i.val+1))).B).card : ℝ)} := by
  let E := fun i : ℕ => originChange (f (w i)).B (f (w (i+1))).B
  let N := fun ω : Environment => (Finset.univ.filter fun i : Fin t => ω ∈ E i).card
  have hm : Measurable N := by
    unfold N
    simp only [Finset.card_filter]
    exact Finset.measurable_sum _ fun i _ => Measurable.ite
      (originChange_measurable _ _ (f (w i)).rep.1 (f (w (i.val+1))).rep.1)
      measurable_const measurable_const
  have hA : MeasurableSet {ω | T ≤ (N ω : ℝ)} :=
    measurableSet_le measurable_const ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp hm)
  rw [←(LPP.iid_translate LPP.uniformWeights x).measureReal_preimage hA.nullMeasurableSet]
  have ho : ∀ᵐ ω ∂LPP.iid LPP.uniformWeights, ∀ i : ℕ,
      F.J x (w i) ω ≠ F.J x (w (i+1)) ω ↔ LPP.translate x ω ∈ E i :=
    ae_all_iff.mpr fun i => J_originChange F _ _ (hw (Nat.le_succ i)) x
  apply measureReal_congr
  filter_upwards [ho] with ω hω
  change (T ≤ (((Finset.range t).filter fun i => F.J x (w i) ω ≠ F.J x (w (i+1)) ω).card : ℝ)) ↔
    (T ≤ (N (LPP.translate x ω) : ℝ))
  have he : ((Finset.range t).filter fun i => F.J x (w i) ω ≠ F.J x (w (i+1)) ω).card =
      N (LPP.translate x ω) := by
    rw [Finset.filter_congr (fun i _ => hω i)]
    simp only [N, Finset.card_filter]
    exact (Fin.sum_univ_eq_sum_range (fun i => if LPP.translate x ω ∈ E i then 1 else 0) t).symm
  rw [he]

/-- A bound on sufficiently fine disjoint intervals at the origin
controls every finite monotone sample at every site. -/
theorem tubeGrid_transfer (F : UniformBusemannFamily)
    (f : ∀ d : Icc a b, UniformTilt Bm d) (ε T P : ℝ) (hε : 0 < ε)
    (h : ∀ {J : Type} [Fintype J] (lo hi : J → Icc a b),
      (∀ j, lo j ≤ hi j) → (∀ i j, i ≠ j → hi i ≤ lo j ∨ hi j ≤ lo i) →
      (∀ j, (hi j:ℝ) - lo j ≤ ε) →
      (LPP.iid LPP.uniformWeights).real {ω | T ≤
        ((Finset.univ.filter fun j => ω ∈ originChange (f (lo j)).B (f (hi j)).B).card:ℝ)} ≤ P)
    (x : LPP.Site) (s : ℕ) (z : ℕ → Icc a b) (hz : Monotone z) :
    (LPP.iid LPP.uniformWeights).real {ω | T ≤
      (((Finset.range s).filter fun j => F.J x (z j) ω ≠ F.J x (z (j+1)) ω).card : ℝ)} ≤ P := by
  obtain ⟨t, w, hw, hmesh, hcover⟩ := tubeGrid_refine s z ε hε
  refine le_trans (b := (LPP.iid LPP.uniformWeights).real {ω | T ≤
    (((Finset.range t).filter fun i => F.J x (w i) ω ≠ F.J x (w (i+1)) ω).card : ℝ)}) ?_ ?_
  · apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae
    filter_upwards [tubeGrid_refine_count F x s t z w hz hw hcover] with ω hω hT
    exact le_trans hT (Nat.cast_le.mpr hω)
  · rw [tubeGrid_move_origin F f x t w hw T]
    refine h (fun i : Fin t => w i) (fun i => w (i.val+1)) (fun i => hw (Nat.le_succ _))
      ?_ (fun i => hmesh i i.isLt)
    intro i j hij
    rcases lt_or_gt_of_ne hij with h'|h'
    · exact .inl (hw h')
    · exact .inr (hw h')

#print axioms tubeGrid_refine
#print axioms tubeGrid_refine_count
#print axioms tubeGrid_move_origin
#print axioms tubeGrid_transfer
end KpzJumpAudit.FiniteLPP
