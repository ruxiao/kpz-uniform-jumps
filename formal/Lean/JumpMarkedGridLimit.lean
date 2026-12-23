import JumpMarkedGridFinite

noncomputable section
open Classical MeasureTheory Set Filter Topology LPP
open scoped ENNReal
namespace KpzJumpAudit.FiniteLPP

variable {a b Bm : ℝ} (f : ∀ d : Icc a b, UniformTilt Bm d)

/-- The limiting mesh of slopes, with no interpolation between stages. -/
def markedGridSlopes (s : ℕ → Finset (Icc a b)) : Set (Icc a b) :=
  ⋃ n, (s n : Set (Icc a b))

theorem markedGridSlopes_countable (s : ℕ → Finset (Icc a b)) :
    (markedGridSlopes s).Countable :=
  countable_iUnion fun n => (s n).countable_toSet

theorem markedGridSlopes_exhaust {S : Set (Icc a b)} (hS : S.Countable) :
    ∃ s : ℕ → Finset (Icc a b), Monotone s ∧ markedGridSlopes s = S := by
  by_cases hs : S.Nonempty
  · obtain ⟨w, rfl⟩ := hS.exists_eq_range hs
    refine ⟨fun n => (Finset.range n).image w,
      fun _ _ h => Finset.image_subset_image (Finset.range_mono h), ?_⟩
    ext d
    constructor
    · intro hd
      obtain ⟨n, hn⟩ := mem_iUnion.mp hd
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hn
      exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact mem_iUnion.mpr ⟨i+1, Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_self _))⟩
  · exact ⟨fun _ => ∅, monotone_const, by simp [markedGridSlopes, not_nonempty_iff_eq_empty.mp hs]⟩

theorem markedGrid_prob_tendsto (s : ℕ → Finset (Icc a b)) (hs : Monotone s) (k : ℕ) :
    Tendsto (fun n => (iid uniformWeights).real (markedSurvival f (s n) k)) atTop
      (𝓝 ((iid uniformWeights).real (markedSurvival f (markedGridSlopes s) k))) :=
  markedSurvival_prob_tendsto f (S := fun n => (s n : Set (Icc a b))) (fun _ _ h => hs h) k

/-- A single constant controls the survival probability on every
countable deterministic mesh in the interval. -/
theorem markedSurvival_countable_power (hab : a ≤ b) (hBm : 0 < Bm) :
    ∃ C : ℝ, 0 < C ∧ ∀ S : Set (Icc a b), S.Countable → ∀ k : ℕ,
      (iid uniformWeights).real (markedSurvival f S k) ≤ C * ((k:ℝ)+1)^(-(5:ℝ)/4) := by
  obtain ⟨C, hC, hpow⟩ := markedSurvival_finite_power f hab hBm
  refine ⟨C, hC, ?_⟩
  intro S hS k
  obtain ⟨s, hs, rfl⟩ := markedGridSlopes_exhaust hS
  exact le_of_tendsto (markedGrid_prob_tendsto f s hs k)
    (Eventually.of_forall fun n => hpow (s n) k)

theorem markedSurvival_summable (hab : a ≤ b) (hBm : 0 < Bm)
    {S : Set (Icc a b)} (hS : S.Countable) :
    Summable fun k => (iid uniformWeights).real (markedSurvival f S k) := by
  obtain ⟨C, _, hpow⟩ := markedSurvival_countable_power f hab hBm
  have hs : Summable (fun k : ℕ => (k:ℝ)^(-(5:ℝ)/4)) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  apply Summable.of_nonneg_of_le (fun _ => measureReal_nonneg) (hpow S hS)
  simpa only [Nat.cast_add, Nat.cast_one] using ((summable_nat_add_iff 1).mpr hs).mul_left C

private theorem marked_count_integral {g : ℕ → ℝ} (hg : Summable g) :
    (∫ k, g k ∂Measure.count) = ∑' k, g k := by
  rw [integral_countable (integrable_count_iff.mpr hg.norm)]
  simp [measureReal_def]

/-- Dominated convergence on the counting measure of ages. The limiting
survival probabilities themselves are a summable dominating sequence by
the power estimate, independently of the mesh cardinalities. -/
theorem markedGrid_tsum_tendsto (hab : a ≤ b) (hBm : 0 < Bm)
    (s : ℕ → Finset (Icc a b)) (hs : Monotone s) :
    Tendsto (fun n => ∑' k, (iid uniformWeights).real (markedSurvival f (s n) k)) atTop
      (𝓝 (∑' k, (iid uniformWeights).real (markedSurvival f (markedGridSlopes s) k))) := by
  let g := fun k => (iid uniformWeights).real (markedSurvival f (markedGridSlopes s) k)
  let p := fun n k => (iid uniformWeights).real (markedSurvival f (s n) k)
  have hg : Summable g := markedSurvival_summable f hab hBm (markedGridSlopes_countable s)
  have hp (n : ℕ) : Summable (p n) := markedSurvival_summable f hab hBm (s n).countable_toSet
  have hle (n k : ℕ) : ‖p n k‖ ≤ g k := by
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ p n k from measureReal_nonneg)]
    exact measureReal_mono (markedSurvival_mono f
      (subset_iUnion (fun n => (s n : Set (Icc a b))) n) k)
  have h := tendsto_integral_of_dominated_convergence (μ := Measure.count) (F := p) (f := g) g
    (fun n => (measurable_of_countable _).aestronglyMeasurable)
    (integrable_count_iff.mpr hg.norm) (fun n => ae_of_all _ (hle n))
    (ae_of_all _ (markedGrid_prob_tendsto f s hs))
  simp only [fun n => marked_count_integral (hp n), marked_count_integral hg] at h
  exact h

variable (F : UniformBusemannFamily) (x : LPP.Site)

/-- Supremum of the distinct-value change counts on the finite stages. -/
def markedGridChangeLimit (s : ℕ → Finset (Icc a b)) (ω : Stationary.Environment) : ℝ≥0∞ :=
  ⨆ n, markedGridChanges F x (s n) ω

theorem markedGridChangeLimit_measurable (s : ℕ → Finset (Icc a b)) :
    Measurable (markedGridChangeLimit F x s) :=
  Measurable.iSup fun n => markedGridChanges_measurable F x (s n)

theorem markedGridChangeLimit_expectation (hab : a ≤ b) (hBm : 0 < Bm)
    (s : ℕ → Finset (Icc a b)) (hs : Monotone s) :
    (∫⁻ ω, markedGridChangeLimit F x s ω ∂iid uniformWeights) =
      ENNReal.ofReal (∑' k, (iid uniformWeights).real
        (markedSurvival f (markedGridSlopes s) k)) := by
  let X := fun n => markedGridChanges F x (s n)
  have hm : Monotone X := fun _ _ h => markedGridChanges_mono F x (hs h)
  have hI : Monotone (fun n => ∫⁻ ω, X n ω ∂iid uniformWeights) :=
    fun _ _ h => lintegral_mono (hm h)
  unfold markedGridChangeLimit
  rw [lintegral_iSup (fun n => markedGridChanges_measurable F x (s n)) hm]
  apply tendsto_nhds_unique (tendsto_atTop_iSup hI)
  simp only [X, fun n => markedGrid_finite_expectation f F x (s n)]
  exact ENNReal.tendsto_ofReal (markedGrid_tsum_tendsto f hab hBm s hs)

theorem markedGridChangeLimit_integrable (hab : a ≤ b) (hBm : 0 < Bm)
    (s : ℕ → Finset (Icc a b)) (hs : Monotone s) :
    (∀ᵐ ω ∂iid uniformWeights, markedGridChangeLimit F x s ω < ∞) ∧
    Integrable (fun ω => (markedGridChangeLimit F x s ω).toReal) (iid uniformWeights) ∧
    (∫ ω, (markedGridChangeLimit F x s ω).toReal ∂iid uniformWeights) =
      ∑' k, (iid uniformWeights).real (markedSurvival f (markedGridSlopes s) k) := by
  have h := markedGridChangeLimit_expectation f F x hab hBm s hs
  have hf : (∫⁻ ω, markedGridChangeLimit F x s ω ∂iid uniformWeights) ≠ ∞ :=
    h.symm ▸ ENNReal.ofReal_ne_top
  have hm := markedGridChangeLimit_measurable F x s
  have ha := ae_lt_top hm hf
  refine ⟨ha, integrable_toReal_of_lintegral_ne_top hm.aemeasurable hf, ?_⟩
  rw [integral_toReal hm.aemeasurable ha, h, ENNReal.toReal_ofReal
    (tsum_nonneg fun _ => measureReal_nonneg)]

#print axioms markedSurvival_countable_power
#print axioms markedSurvival_summable
#print axioms markedGrid_tsum_tendsto
#print axioms markedGridChangeLimit_integrable
end KpzJumpAudit.FiniteLPP
