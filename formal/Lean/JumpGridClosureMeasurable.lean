import JumpGridClosureCount

noncomputable section
open Classical MeasureTheory Set Filter Topology
open scoped ENNReal
namespace KpzJumpAudit

variable {Ω : Type*} [MeasurableSpace Ω] {a b : ℝ} {f : ℝ → ℝ}

theorem measurable_gridChanges (n : ℕ) (z : ℕ → Icc a b) (U : Ω → ℝ → ℝ)
    (hm : ∀ x, Measurable fun ω => U ω x) :
    Measurable fun ω => gridChanges n z (U ω) := by
  simp only [gridChanges, Finset.card_filter]
  exact Finset.measurable_sum _ fun j _ =>
    Measurable.ite (measurableSet_eq_fun (hm _) (hm _)).compl measurable_const measurable_const

/-- Left endpoint test using only a fixed countable family of samples. -/
def jumpAtCount (f : ℝ → ℝ) (a : ℝ) : ℕ :=
  liminf (fun n : ℕ => if f (a - 1/((n:ℝ)+1)) = f a then 0 else 1) atTop

theorem LocalJumpStep.jumpAtCount_eq (hf : LocalJumpStep f) (a : ℝ) :
    jumpAtCount f a = if ContinuousAt f a then 0 else 1 := by
  have ht : Tendsto (fun n : ℕ => a - 1/((n:ℝ)+1)) atTop (𝓝[<] a) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n => ?_⟩
    · simpa only [sub_zero] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub a
    · exact sub_lt_self a (by positivity : (0:ℝ) < 1 / ((n:ℝ)+1))
  rw [jumpAtCount]
  refine (liminf_congr (v := fun _ => if ContinuousAt f a then 0 else 1) ?_).trans (liminf_const _)
  by_cases ha : ContinuousAt f a
  · filter_upwards [ht.eventually ((hf.locally_constant ha).filter_mono nhdsWithin_le_nhds)]
      with n hn
    rw [ite_eq_left hn, ite_eq_left ha]
  · obtain ⟨c, hc⟩ := hf.left a
    have hne : c ≠ f a := by
      intro he
      apply ha
      rw [continuousAt_iff_continuous_left_right, ← continuousWithinAt_Iio_iff_Iic]
      exact ⟨tendsto_const_nhds.congr' (hc.mono fun _ h => (h.trans he).symm), hf.right_cont a⟩
    filter_upwards [ht.eventually hc] with n hn
    rw [hn, ite_eq_right hne, ite_eq_right ha]

/-- A measurable count for the closed interval [a,b]. At every locally
finite step path this is the cardinality of the true discontinuity set,
including a possible jump at a. -/
def jumpCount (f : ℝ → ℝ) (a b : ℝ) : ℕ :=
  if h : a ≤ b then
    let G := Classical.choice (denseJumpGrid_nonempty h)
    liminf (fun n => gridChanges (G.len n) (G.z n) f) atTop + jumpAtCount f a
  else 0

theorem measurable_jumpCount (U : Ω → ℝ → ℝ) (hm : ∀ x, Measurable fun ω => U ω x) (a b : ℝ) :
    Measurable fun ω => jumpCount (U ω) a b := by
  by_cases h : a ≤ b
  · simp only [jumpCount, dite_eq_left h]
    apply Measurable.add
    · exact Measurable.liminf fun _ => measurable_gridChanges _ _ U hm
    · exact Measurable.liminf fun _ =>
        Measurable.ite (measurableSet_eq_fun (hm _) (hm a)) measurable_const measurable_const
  · simp [jumpCount, h, measurable_const]

theorem LocalJumpStep.jumpCount_eq (hf : LocalJumpStep f) (a b : ℝ) :
    jumpCount f a b = (jumpPoints f a b).ncard := by
  by_cases h : a ≤ b
  · let G := Classical.choice (denseJumpGrid_nonempty h)
    have hlim : liminf (fun n => gridChanges (G.len n) (G.z n) f) atTop =
        (jumpPoints f a b \ {a}).ncard :=
      (liminf_congr (hf.eventually_gridChanges G)).trans (liminf_const _)
    simp only [jumpCount, dite_eq_left h, hf.jumpAtCount_eq]
    rw [hlim]
    by_cases ha : ContinuousAt f a
    · rw [ite_eq_left ha, Nat.add_zero, Set.sdiff_singleton_eq_self (s := jumpPoints f a b) (a := a) (fun hh => hh.2 ha)]
    · have hm : a ∈ jumpPoints f a b := ⟨⟨le_rfl, h⟩, ha⟩
      rw [ite_eq_right ha, ← Set.ncard_insert_of_notMem (a := a) (s := jumpPoints f a b \ {a}) (by simp)
        (hf.jumps a b).sdiff, Set.insert_sdiff_self_of_mem hm]
  · simp [jumpCount, h, jumpPoints]

/-- The exact discontinuity-set count is measurable modulo a null set,
and the displayed version above is measurable without completion. -/
theorem ae_jumpCount_eq (μ : Measure Ω) (U : Ω → ℝ → ℝ)
    (hs : ∀ᵐ ω ∂μ, LocalJumpStep (U ω)) :
    ∀ᵐ ω ∂μ, ∀ a b, jumpCount (U ω) a b = (jumpPoints (U ω) a b).ncard :=
  hs.mono fun _ h => h.jumpCount_eq

theorem aemeasurable_jumpPoints_ncard (μ : Measure Ω) (U : Ω → ℝ → ℝ)
    (hm : ∀ x, Measurable fun ω => U ω x) (hs : ∀ᵐ ω ∂μ, LocalJumpStep (U ω)) (a b : ℝ) :
    AEMeasurable (fun ω => (jumpPoints (U ω) a b).ncard) μ :=
  (measurable_jumpCount U hm a b).aemeasurable.congr
    ((ae_jumpCount_eq μ U hs).mono fun _ h => h a b)

/-- For fixed intervals with no jump at the left endpoint almost surely,
any uniform moment or tail bound on the finite meshes passes to the
closed-interval count. No continuity of the test function is needed. -/
theorem jumpCount_lintegral_le_of_grid (μ : Measure Ω) (U : Ω → ℝ → ℝ)
    (hm : ∀ x, Measurable fun ω => U ω x) (hs : ∀ᵐ ω ∂μ, LocalJumpStep (U ω))
    (ha : ∀ᵐ ω ∂μ, ContinuousAt (U ω) a) (hab : a ≤ b)
    (Φ : ℕ → ℝ≥0∞) (C : ℝ≥0∞)
    (h : ∀ (n : ℕ) (z : ℕ → Icc a b), Monotone z →
      (∫⁻ ω, Φ (gridChanges n z (U ω)) ∂μ) ≤ C) :
    (∫⁻ ω, Φ (jumpCount (U ω) a b) ∂μ) ≤ C := by
  let G := Classical.choice (denseJumpGrid_nonempty hab)
  let Y := fun n ω => Φ (gridChanges (G.len n) (G.z n) (U ω))
  have hY : ∀ n, Measurable (Y n) := fun n =>
    (measurable_of_countable Φ).comp (measurable_gridChanges (G.len n) (G.z n) U hm)
  calc
    _ = ∫⁻ ω, liminf (fun n => Y n ω) atTop ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [hs, ha] with ω hω he
      rw [hω.jumpCount_eq]
      refine ((liminf_congr (v := fun _ => Φ (jumpPoints (U ω) a b).ncard) ?_).trans
        (liminf_const _)).symm
      exact (hω.eventually_gridChanges_closed he G).mono fun _ h' => congrArg Φ h'
    _ ≤ _ := (lintegral_liminf_le hY).trans
      (liminf_le_of_frequently_le' (Eventually.of_forall fun n => h _ _ (G.mono n)).frequently)


/-- Expected change count is the sum of edge probabilities, also for
nonmonotone step paths. -/
theorem gridChanges_lintegral (μ : Measure Ω) [IsProbabilityMeasure μ]
    (n : ℕ) (z : ℕ → Icc a b) (U : Ω → ℝ → ℝ)
    (hm : ∀ x, Measurable fun ω => U ω x) :
    (∫⁻ ω, (gridChanges n z (U ω) : ℝ≥0∞) ∂μ) =
    ENNReal.ofReal (∑ j ∈ Finset.range n, μ.real {ω | U ω (z j) ≠ U ω (z (j+1))}) := by
  let A := fun j => {ω | U ω (z j) ≠ U ω (z (j+1))}
  have hA : ∀ j, MeasurableSet (A j) :=
    fun j => (measurableSet_eq_fun (hm _) (hm _)).compl
  let Y : ℕ → Ω → ℝ≥0∞ := fun j => (A j).indicator 1
  have hY : ∀ j, Measurable (Y j) := fun j => measurable_const.indicator (hA j)
  calc
    _ = ∫⁻ ω, ∑ j ∈ Finset.range n, Y j ω ∂μ := by
      simp [gridChanges, Finset.card_filter, Y, A, Set.indicator]
    _ = _ := by
      rw [lintegral_finsetSum _ (fun j _ => hY j),
        ENNReal.ofReal_sum_of_nonneg (fun _ _ => measureReal_nonneg)]
      simp only [Y, lintegral_indicator_one (hA _), ofReal_measureReal (measure_ne_top μ _)]
      rfl

/-- Comparison with a fixed-slope version needs only a countable
intersection of agreement events. -/
theorem gridChanges_congr_ae (μ : Measure Ω) (U V : Ω → ℝ → ℝ)
    (he : ∀ d, ∀ᵐ ω ∂μ, U ω d = V ω d) (n : ℕ) (z : ℕ → Icc a b) :
    (fun ω => gridChanges n z (U ω)) =ᵐ[μ] fun ω => gridChanges n z (V ω) := by
  have h : ∀ᵐ ω ∂μ, ∀ i, U ω (z i) = V ω (z i) := ae_all_iff.mpr fun i => he _
  filter_upwards [h] with ω hω
  simp only [gridChanges, hω]

/-- A real-valued tail threshold, with no loss when passing to the limit. -/
theorem jumpCount_measureReal_le_of_grid (μ : Measure Ω) [IsProbabilityMeasure μ]
    (U : Ω → ℝ → ℝ)
    (hm : ∀ x, Measurable fun ω => U ω x) (hs : ∀ᵐ ω ∂μ, LocalJumpStep (U ω))
    (ha : ∀ᵐ ω ∂μ, ContinuousAt (U ω) a) (hab : a ≤ b) (r C : ℝ)
    (h : ∀ (n : ℕ) (z : ℕ → Icc a b), Monotone z →
      μ.real {ω | r ≤ (gridChanges n z (U ω) : ℝ)} ≤ C) :
    μ.real {ω | r ≤ (jumpCount (U ω) a b : ℝ)} ≤ C := by
  have hC : 0 ≤ C := measureReal_nonneg.trans (h 0 (fun _ => ⟨a, le_rfl, hab⟩) monotone_const)
  let Φ := fun k : ℕ => if r ≤ (k:ℝ) then (1:ℝ≥0∞) else 0
  have he (V : Ω → ℕ) (hV : Measurable V) :
      (∫⁻ ω, Φ (V ω) ∂μ) = μ {ω | r ≤ (V ω : ℝ)} := by
    have hm' : MeasurableSet {ω | r ≤ (V ω : ℝ)} := measurableSet_le measurable_const ((measurable_of_countable (fun n : ℕ => (n:ℝ))).comp hV)
    simpa [Φ, Set.indicator] using lintegral_indicator_one (μ := μ) hm'
  apply (ENNReal.ofReal_le_ofReal_iff hC).mp
  rw [ofReal_measureReal, ← he _ (measurable_jumpCount U hm a b)]
  refine jumpCount_lintegral_le_of_grid μ U hm hs ha hab Φ _ ?_
  intro n z hz
  rw [he _ (measurable_gridChanges n z U hm)]
  simpa only [ofReal_measureReal (measure_ne_top μ _)] using ENNReal.ofReal_le_ofReal (h n z hz)

#print axioms gridChanges_lintegral
#print axioms jumpCount_measureReal_le_of_grid
#print axioms measurable_jumpCount
#print axioms LocalJumpStep.jumpCount_eq
#print axioms aemeasurable_jumpPoints_ncard
#print axioms jumpCount_lintegral_le_of_grid
end KpzJumpAudit
