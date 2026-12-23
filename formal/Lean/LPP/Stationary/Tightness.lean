module

public import LPP.Stationary.Average

/-!
# Tightness from two averaged edge bounds, p. 35

The vertical first moment may be bounded only after averaging the time
origin. Translating a tail event costs at most the boundary error of the
average, which tends to zero. The proof then extends tightness from the
edges at the origin to every fixed height.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal

namespace LPP.Stationary

variable {π : ProbabilityMeasure Environment} {τ : ℕ → ProbabilityMeasure State}
  {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : ℝ} {C : ℝ → ℝ}

private def tailBound (τ : ℕ → ProbabilityMeasure State) (f : State → ℝ) : Prop :=
  ∀ ε : ℝ≥0∞, 0 < ε → ∃ b : ℝ,
    ∀ᶠ n in atTop, (average τ n : Measure State) {s | b < |f s|} ≤ ε

private theorem tailBound.add {f g : State → ℝ} (hf : tailBound τ f) (hg : tailBound τ g) :
    tailBound τ (f + g) := by
  intro ε hε
  obtain ⟨a, ha⟩ := hf _ (ENNReal.half_pos hε.ne')
  obtain ⟨b, hb⟩ := hg _ (ENNReal.half_pos hε.ne')
  refine ⟨a + b, ?_⟩
  filter_upwards [ha, hb] with n h₁ h₂
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans
    ((add_le_add h₁ h₂).trans_eq (ENNReal.add_halves _)))
  intro s hs
  by_contra h₀
  have h := not_or.mp (show ¬(a < |f s| ∨ b < |g s|) from h₀)
  exact not_lt_of_ge ((abs_add_le (f s) (g s)).trans
    (add_le_add (not_lt.mp h.1) (not_lt.mp h.2))) hs

private theorem tailBound.neg {f : State → ℝ} (hf : tailBound τ f) : tailBound τ (-f) := by
  simpa only [tailBound, Pi.neg_apply, abs_neg] using hf

private theorem tailBound.const (c : ℝ) : tailBound τ (fun _ ↦ c) := by
  intro ε _
  exact ⟨|c|, Eventually.of_forall fun _ ↦ by simp⟩

private theorem tailBound.of_first {f : State → ℝ} (hf : Continuous f) {B : ℝ}
    (hb : ∀ n, eLpNorm f 1 (average τ n : Measure State) ≤ ENNReal.ofReal B) :
    tailBound τ f := by
  intro ε hε
  obtain ⟨k, hk⟩ := ((ratio_tendsto_zero B).eventually (gt_mem_nhds hε)).exists
  let b : ℝ := ((k + 1 : ℕ) : ℝ)
  have hb' : 0 < b := by unfold b; positivity
  refine ⟨b, Eventually.of_forall fun n ↦ ?_⟩
  have ht := meas_ge_le_lintegral_div (μ := (average τ n : Measure State))
    hf.measurable.eNorm.aemeasurable (ENNReal.ofReal_pos.mpr hb').ne' ENNReal.ofReal_ne_top
  rw [← eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable] at ht
  refine (measure_mono ?_).trans (ht.trans ((ENNReal.div_le_div_right (hb n) _).trans ?_))
  · intro s hs
    change ENNReal.ofReal b ≤ ‖f s‖ₑ
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (le_of_lt hs)
  · rw [ENNReal.div_eq_inv_mul]
    simpa only [b, ENNReal.ofReal_natCast] using hk.le

private theorem TimeTranslates.tail_shift (h : TimeTranslates τ π) {f : State → ℝ}
    (hf : Continuous f) (hb : tailBound τ f) (v : Site) :
    tailBound τ (f ∘ shift v) := by
  intro ε hε
  have hp := ENNReal.half_pos hε.ne'
  obtain ⟨a, ha⟩ := hb _ hp
  refine ⟨a, ?_⟩
  filter_upwards [ha, (ratio_tendsto_zero v.2.natAbs).eventually (gt_mem_nhds hp)] with n hn he
  exact (h.average_shift v n {s | a < |f s|}
    (measurableSet_lt measurable_const hf.abs.measurable)).trans
    ((add_le_add hn he.le).trans_eq (ENNReal.add_halves _))

private theorem TimeTranslates.tail_increment (h : TimeTranslates τ π)
    (hh : ∀ n, HorizontalMoments (average τ n) p C)
    {D : ℝ} (hv : ∀ n, eLpNorm (fromZero (0, 1)) 1 (average τ n : Measure State) ≤
      ENNReal.ofReal D) (x : Site) : tailBound τ (fromZero x) := by
  have he : tailBound τ (fromZero (1, 0)) := by
    have hb : tailBound τ (fun s ↦ increment s 0 (1, 0) - p) :=
      tailBound.of_first ((continuous_increment _ _).sub continuous_const) (B := C 1)
        (fun n ↦ by simpa using (hh n).first 1 one_pos)
    have heq : fromZero (1, 0) =
        (fun s ↦ increment s 0 (1, 0) - p) + (fun _ ↦ p) := by
      funext s
      simp [fromZero]
    rw [heq]
    exact hb.add (tailBound.const _)
  have hn := tailBound.of_first (continuous_fromZero _) hv
  let S : AddSubgroup Site := {
    carrier := {u | tailBound τ (fromZero u)}
    zero_mem' := by
      have h0 : fromZero 0 = (fun _ ↦ 0) := by funext s; simp [fromZero, increment]
      change tailBound τ (fromZero 0)
      rw [h0]
      exact tailBound.const _
    add_mem' := by
      intro u v hu hv
      have heq : fromZero (u + v) = fromZero v + (fromZero u ∘ shift v) := by
        funext s
        simp only [Pi.add_apply, Function.comp_apply, fromZero, shift_increment, zero_add,
          increment_add]
      change tailBound τ (fromZero (u + v))
      rw [heq]
      exact tailBound.add hv (h.tail_shift (continuous_fromZero u) hu v)
    neg_mem' := by
      intro u hu
      have heq : fromZero (-u) = -(fromZero u ∘ shift (-u)) := by
        funext s
        simp only [Pi.neg_apply, Function.comp_apply, fromZero, shift_increment, zero_add,
          add_neg_cancel]
        simp only [increment, neg_sub]
      change tailBound τ (fromZero (-u))
      rw [heq]
      exact (h.tail_shift (continuous_fromZero u) hu (-u)).neg }
  have hx : x = x.1 • ((1, 0) : Site) + x.2 • ((0, 1) : Site) := by ext <;> simp
  change x ∈ S
  rw [hx]
  exact S.add_mem (S.zsmul_mem he _) (S.zsmul_mem hn _)


private theorem finite_tight (P : ℕ → ProbabilityMeasure State) (x : Site)
    (ε : ℝ≥0∞) (hε : 0 < ε) (k : ℕ) :
    ∃ K : Set (ℝ × ℝ), IsCompact K ∧ ∀ n < k, (P n : Measure State) {s | s x ∉ K} ≤ ε := by
  induction k with
  | zero => exact ⟨∅, isCompact_empty, by simp⟩
  | succ k ih =>
    obtain ⟨K, hK, h⟩ := ih
    let f : State → ℝ × ℝ := fun s ↦ s x
    have ht : IsTightMeasureSet {((P k).map f : Measure (ℝ × ℝ))} :=
      isTightMeasureSet_singleton
    obtain ⟨L, hL, hl⟩ :=
      isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp ht ε hε
    have hl' := hl _ (Set.mem_singleton _)
    rw [ProbabilityMeasure.map_apply' _ (measurable_pi_apply x).aemeasurable
      hL.measurableSet.compl] at hl'
    refine ⟨K ∪ L, hK.union hL, ?_⟩
    intro n hn
    rcases (Nat.le_of_lt_succ hn).eq_or_lt with rfl | hn'
    · refine (measure_mono ?_).trans hl'
      exact fun _ hs hx ↦ hs (Or.inr hx)
    · refine (measure_mono ?_).trans (h n hn')
      exact fun _ hs hx ↦ hs (Or.inl hx)

private theorem TimeTranslates.zero_height (h : TimeTranslates τ π) (N : ℕ) :
    ∀ᵐ s ∂(average τ N : Measure State), height s 0 = 0 := by
  have ha : MeasurableSet {s | ¬height s 0 = 0} :=
    (isClosed_eq (by unfold height; fun_prop) continuous_const).measurableSet.compl
  rw [ae_iff]
  refine le_antisymm (average_le τ (fun n ↦ ?_) N) bot_le
  rw [← h.spatial n 0, ProbabilityMeasure.map_apply' _
    (continuous_shift _).measurable.aemeasurable ha]
  simp [Set.preimage, shift, height, increment]

/-- Coordinate tightness follows from the two edge estimates on the time
average. No bound on the vertical increment at each separate time is needed. -/
theorem TimeTranslates.tight (h : TimeTranslates τ π) (hμ : ConditionB μ)
    (hm : (π : Measure Environment) = iid μ)
    (hh : ∀ n, HorizontalMoments (average τ n) p C)
    {D : ℝ} (hv : ∀ n, eLpNorm (fromZero (0, 1)) 1 (average τ n : Measure State) ≤
      ENNReal.ofReal D) (x : Site) (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ K : Set (ℝ × ℝ), IsCompact K ∧ ∀ n, (average τ n : Measure State) {s | s x ∉ K} ≤ ε := by
  obtain ⟨b, hb⟩ := h.tail_increment hh hv x ε hε
  obtain ⟨k, hk⟩ := eventually_atTop.mp hb
  obtain ⟨L, hL, hl⟩ := finite_tight (average τ) x ε hε k
  let K := Set.Icc (-b, (0 : ℝ)) (b, (1 : ℝ))
  refine ⟨L ∪ K, hL.union isCompact_Icc, ?_⟩
  intro n
  rcases lt_or_ge n k with hn | hn
  · refine (measure_mono ?_).trans (hl n hn)
    exact fun _ hs hx ↦ hs (Or.inl hx)
  have hp : MeasurePreserving weights (average τ n : Measure State) (iid μ) :=
    ⟨continuous_weights.measurable,
      (congrArg ProbabilityMeasure.toMeasure (h.average_marginal n)).trans hm⟩
  refine (measure_mono_ae ?_).trans (hk n hn)
  filter_upwards [h.zero_height n, hp.quasiMeasurePreserving.ae hμ.ae_weights] with s h0 hw
  intro hs
  by_contra! hle
  rw [fromZero, increment, h0, zero_sub, abs_neg, abs_le] at hle
  exact hs (Or.inr ⟨⟨hle.1, (hw x).1⟩, hle.2, (hw x).2⟩)

end LPP.Stationary

