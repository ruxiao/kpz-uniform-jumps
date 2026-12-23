import JumpMarkedGridEvents

noncomputable section
open Classical MeasureTheory Set Filter Topology LPP
open scoped ENNReal
namespace KpzJumpAudit.FiniteLPP

variable {a b Bm : ℝ} (f : ∀ d : Icc a b, UniformTilt Bm d)

private theorem markedGrid_sorted_slopes (s : Finset (Icc a b)) (hs : s.Nonempty) :
    ∃ z : ℕ → Icc a b, Monotone z ∧ (Finset.range (s.card+1)).image z = s := by
  obtain ⟨z, hz, he⟩ := markedGrid_sorted s hs
  refine ⟨z, hz, ?_⟩
  ext i
  simpa only [Finset.mem_image] using (Finset.ext_iff.mp he i)

theorem markedSurvival_empty (k : ℕ) : markedSurvival f ∅ k = ∅ := by
  ext ω
  simp [markedSurvival]

/-- The finite-grid estimate does not depend on the number or spacing
of the slopes in the mesh. -/
theorem markedSurvival_finite_power (hab : a ≤ b) (hBm : 0 < Bm) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : Finset (Icc a b)) (k : ℕ),
      (iid uniformWeights).real (markedSurvival f s k) ≤ C * ((k:ℝ)+1)^(-(5:ℝ)/4) := by
  obtain ⟨C, hC, hpow⟩ := uniform_birth_grid_power a b Bm hab hBm f
  refine ⟨C, hC, ?_⟩
  intro s k
  by_cases hs : s.Nonempty
  · obtain ⟨z, hz, he⟩ := markedGrid_sorted_slopes s hs
    have h := markedSurvival_image_probability f s.card z hz k
    rw [he] at h
    exact h.trans_le (hpow s.card z hz k)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs, Finset.coe_empty, markedSurvival_empty,
        measureReal_empty]
    positivity

variable (F : UniformBusemannFamily) (x : LPP.Site)

/-- The number of distinct values minus one. Empty grids have count zero. -/
def markedGridChanges (s : Finset (Icc a b)) (ω : Stationary.Environment) : ℝ≥0∞ :=
  (((s.image fun d : Icc a b => F.J x d ω).card - 1 : ℕ) : ℝ≥0∞)

theorem markedGridChanges_measurable (s : Finset (Icc a b)) :
    Measurable (markedGridChanges F x s) :=
  (measurable_of_countable (fun k : ℕ => (↑(k-1:ℕ) : ℝ≥0∞))).comp
    (measurable_grid_card s (fun d => F.J x d) (fun d => F.J_measurable x d))

theorem markedGridChanges_mono {s t : Finset (Icc a b)} (h : s ⊆ t) :
    markedGridChanges F x s ≤ markedGridChanges F x t := by
  intro ω
  exact Nat.cast_le.mpr (Nat.sub_le_sub_right
    (Finset.card_le_card (Finset.image_subset_image (f := fun d : Icc a b => F.J x d ω) h)) 1)

/-- The separation identity (4.2) summed over the adjacent cells of a
mesh and regrouped according to age. -/
theorem markedGrid_separation (n : ℕ) (z : ℕ → Icc a b) (hz : Monotone z) :
    (∑ j ∈ Finset.range n, (iid uniformWeights).real
      {ω | F.J x (z j) ω ≠ F.J x (z (j+1)) ω}) =
    ∑' k, (iid uniformWeights).real
      (markedSurvival f ((Finset.range (n+1)).image z) k) := by
  let g := fun j k => (iid uniformWeights).real
    (actualBirthSurvival (f (z j)).B (f (z (j+1))).B k)
  have hs : ∀ j ∈ Finset.range n, Summable (g j) := fun j _ =>
    (uniform_increment_separation _ _ (hz (Nat.le_succ j)) _ _
      (f (z j)).buse (f (z (j+1))).buse).1
  calc
    _ = ∑ j ∈ Finset.range n, ∑' k, g j k :=
      Finset.sum_congr rfl fun j _ => F.J_separation (hz (Nat.le_succ j))
        (f (z j)).rep.1 (f (z (j+1))).rep.1 (f (z j)).buse (f (z (j+1))).buse x
    _ = ∑' k, ∑ j ∈ Finset.range n, g j k := (Summable.tsum_finsetSum hs).symm
    _ = _ := tsum_congr fun k => (markedSurvival_image_probability f n z hz k).symm

/-- Finite intensity identity. The increments may be any measurable
version of the Busemann family at any fixed site. -/
theorem markedGrid_finite_expectation (s : Finset (Icc a b)) :
    (∫⁻ ω, markedGridChanges F x s ω ∂iid uniformWeights) =
      ENNReal.ofReal (∑' k, (iid uniformWeights).real (markedSurvival f s k)) := by
  by_cases hs : s.Nonempty
  · obtain ⟨z, hz, he⟩ := markedGrid_sorted_slopes s hs
    have h := grid_card_expectation (iid uniformWeights)
      (fun d : Icc a b => F.J x d) (fun d => F.J_measurable x d)
      (fun d e h => F.J_order x d e h) z hz s.card
    rw [markedGrid_separation f F x s.card z hz, he] at h
    have hcard (ω : Stationary.Environment) :
        (((Finset.range (s.card+1)).image fun j => F.J x (z j) ω).card : ℝ≥0∞)
          = markedGridChanges F x s ω + 1 := by
      have hi : (Finset.range (s.card+1)).image (fun j => F.J x (z j) ω) =
          s.image (fun d : Icc a b => F.J x d ω) := by
        rw [← Function.comp_def (fun d : Icc a b => F.J x d ω) z, ← Finset.image_image, he]
      rw [hi]
      have hp := Finset.card_pos.mpr (hs.image (fun d : Icc a b => F.J x d ω))
      unfold markedGridChanges
      rw [← Nat.cast_one (R := ℝ≥0∞), ← Nat.cast_add, Nat.sub_add_cancel hp]
    simp only [hcard, lintegral_add_right _ measurable_const, lintegral_const, measure_univ,
      mul_one] at h
    exact (ENNReal.add_left_inj ENNReal.one_ne_top).mp h
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
    simp [markedGridChanges, markedSurvival_empty]

#print axioms markedSurvival_finite_power
#print axioms markedGridChanges_measurable
#print axioms markedGrid_finite_expectation
end KpzJumpAudit.FiniteLPP
