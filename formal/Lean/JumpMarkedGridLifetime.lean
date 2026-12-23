import JumpMarkedGridCount

noncomputable section
open Classical MeasureTheory Set Filter Topology LPP
open scoped ENNReal
namespace KpzJumpAudit.FiniteLPP

variable {a b Bm : ℝ} (f : ∀ d : Icc a b, UniformTilt Bm d)

/-- Number of successive surviving layers, including the birth layer.
This is zero if the mesh detects no birth. It is defined even on
exceptional samples with infinitely many surviving layers. -/
def markedLifetime (S : Set (Icc a b)) (ω : Stationary.Environment) : ℝ≥0∞ :=
  ∑' k, (markedSurvival f S k).indicator (fun _ => (1:ℝ≥0∞)) ω

theorem markedLifetime_measurable {S : Set (Icc a b)} (hS : S.Countable) :
    Measurable (markedLifetime f S) :=
  Measurable.tsum fun k => measurable_const.indicator (markedSurvival_measurable f hS k)

theorem markedLifetime_tail (S : Set (Icc a b)) (k : ℕ) (ω : Stationary.Environment) :
    (k:ℝ≥0∞) < markedLifetime f S ω ↔ ω ∈ markedSurvival f S k := by
  let u := fun j => (markedSurvival f S j).indicator (fun _ => (1:ℝ≥0∞)) ω
  change (k:ℝ≥0∞) < ∑' j, u j ↔ _
  constructor
  · intro h
    by_contra hk
    have hz (j : ℕ) (hj : j ∉ Finset.range k) : u j = 0 := by
      have hj' : k ≤ j := le_of_not_gt (fun h => hj (Finset.mem_range.mpr h))
      exact Set.indicator_of_notMem (fun hw => hk (markedSurvival_antitone f S hj' hw)) _
    apply h.not_ge
    rw [tsum_eq_sum hz]
    exact (Finset.sum_le_sum (s := Finset.range k) (g := fun _ => (1:ℝ≥0∞))
      (fun j _ => by simp [u, Set.indicator]; split <;> simp)).trans_eq (by simp)
  · intro hk
    refine lt_of_lt_of_le ?_ (sum_le_tsum (f := u) (Finset.range (k+1)))
    have hu (j : ℕ) (hj : j ∈ Finset.range (k+1)) : u j = 1 :=
      Set.indicator_of_mem (markedSurvival_antitone f S (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) hk) _
    rw [Finset.sum_congr rfl hu]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    exact_mod_cast Nat.lt_succ_self k

theorem markedLifetime_lintegral (hab : a ≤ b) (hBm : 0 < Bm)
    {S : Set (Icc a b)} (hS : S.Countable) :
    (∫⁻ ω, markedLifetime f S ω ∂iid uniformWeights) =
      ENNReal.ofReal (∑' k, (iid uniformWeights).real (markedSurvival f S k)) := by
  have hs := markedSurvival_summable f hab hBm hS
  unfold markedLifetime
  rw [lintegral_tsum (fun k => (measurable_const.indicator
      (markedSurvival_measurable f hS k)).aemeasurable),
    ENNReal.ofReal_tsum_of_nonneg (fun _ => measureReal_nonneg) hs]
  apply tsum_congr
  intro k
  rw [ofReal_measureReal (measure_ne_top _ _)]
  exact lintegral_indicator_one (markedSurvival_measurable f hS k)

theorem markedLifetime_integral (hab : a ≤ b) (hBm : 0 < Bm)
    {S : Set (Icc a b)} (hS : S.Countable) :
    (∀ᵐ ω ∂iid uniformWeights, markedLifetime f S ω < ∞) ∧
    Integrable (fun ω => (markedLifetime f S ω).toReal) (iid uniformWeights) ∧
    (∫ ω, (markedLifetime f S ω).toReal ∂iid uniformWeights) =
      ∑' k, (iid uniformWeights).real (markedSurvival f S k) := by
  have he := markedLifetime_lintegral f hab hBm hS
  have hf : (∫⁻ ω, markedLifetime f S ω ∂iid uniformWeights) ≠ ∞ :=
    he.symm ▸ ENNReal.ofReal_ne_top
  have hm := markedLifetime_measurable f hS
  have hfin := ae_lt_top hm hf
  exact ⟨hfin, integrable_toReal_of_lintegral_ne_top hm.aemeasurable hf,
    by rw [integral_toReal hm.aemeasurable hfin, he,
      ENNReal.toReal_ofReal (tsum_nonneg fun _ => measureReal_nonneg)]⟩

/-- The mean lifetime on this mesh is the intensity of actual jumps. -/
theorem markedLifetime_jump_intensity (hab : a ≤ b) (hBm : 0 < Bm)
    {S : Set (Icc a b)} (hS : S.Countable) (hcover : markedTestSlopes a b ⊆ S)
    (F : UniformBusemannFamily) (x : LPP.Site) :
    (∫ ω, ((jumpPoints (F.JRight x ω) a b).ncard : ℝ) ∂iid uniformWeights) =
      ∫ ω, (markedLifetime f S ω).toReal ∂iid uniformWeights :=
  (marked_jumpPoints_intensity F x f hab hBm hS hcover).2.trans
    (markedLifetime_integral f hab hBm hS).2.2.symm

theorem markedLifetime_mono {S T : Set (Icc a b)} (h : S ⊆ T) :
    markedLifetime f S ≤ markedLifetime f T := by
  intro ω
  exact tsum_le_tsum fun k =>
    Set.indicator_le_indicator_of_subset (markedSurvival_mono f h k) (fun _ => zero_le_one) ω

/-- Adding countably many test directions can only increase the number
of surviving layers. Equality of the two intensities therefore gives
equality of the lifetimes on a common full event. -/
theorem markedLifetime_refine_ae (hab : a ≤ b) (hBm : 0 < Bm)
    {S T : Set (Icc a b)} (hT : T.Countable)
    (hcover : markedTestSlopes a b ⊆ S) (hsub : S ⊆ T) :
    markedLifetime f S =ᵐ[iid uniformWeights] markedLifetime f T := by
  have hS := hT.mono hsub
  have h₁ := markedLifetime_lintegral f hab hBm hS
  have h₂ := markedLifetime_lintegral f hab hBm hT
  obtain ⟨F⟩ := uniformBusemannFamily_nonempty
  have hA := (marked_jumpCount_intensity F 0 f hab hBm hS hcover).2
  have hB := (marked_jumpCount_intensity F 0 f hab hBm hT (hcover.trans hsub)).2
  exact ae_eq_of_ae_le_of_lintegral_le (ae_of_all _ (markedLifetime_mono f hsub))
    (by rw [h₁]; exact ENNReal.ofReal_ne_top)
    (markedLifetime_measurable f hT).aemeasurable (by rw [h₁, h₂, ← hA, ← hB])

/-- All ages agree simultaneously for any two fixed countable meshes
containing the test slopes. -/
theorem markedSurvival_mesh_ae (hab : a ≤ b) (hBm : 0 < Bm)
    {S T : Set (Icc a b)} (hS : S.Countable) (hT : T.Countable)
    (hcS : markedTestSlopes a b ⊆ S) (hcT : markedTestSlopes a b ⊆ T) :
    ∀ᵐ ω ∂iid uniformWeights, ∀ k, ω ∈ markedSurvival f S k ↔ ω ∈ markedSurvival f T k := by
  have hs := markedLifetime_refine_ae f hab hBm (hS.union hT) hcS Set.subset_union_left
  have ht := markedLifetime_refine_ae f hab hBm (hS.union hT) hcT Set.subset_union_right
  filter_upwards [hs.trans ht.symm] with ω he k
  rw [← markedLifetime_tail, ← markedLifetime_tail, he]

/-- The countable-mesh event is a measurable representative of the
essential union over all deterministic tilt pairs in the interval. The
null set in the pairwise inclusion may depend on the two tilts. -/
theorem markedSurvival_essential_union (hab : a ≤ b) (hBm : 0 < Bm)
    (k : ℕ) (A : Set Stationary.Environment) :
    (∀ᵐ ω ∂iid uniformWeights, ω ∈ markedSurvival f (markedTestSlopes a b) k → ω ∈ A) ↔
    ∀ d e : Icc a b, d < e → ∀ᵐ ω ∂iid uniformWeights,
      ω ∈ actualBirthSurvival (f d).B (f e).B k → ω ∈ A := by
  let S := markedTestSlopes a b
  have hS : S.Countable := markedTestSlopes_countable a b
  constructor
  · intro h d e hde
    let T := insert d (insert e S)
    have hT : T.Countable := (hS.insert e).insert d
    have hST : S ⊆ T := fun _ hw => Or.inr (Or.inr hw)
    filter_upwards [h, markedSurvival_mesh_ae f hab hBm hS hT Subset.rfl hST] with ω hω he hw
    exact hω ((he k).mpr ⟨d, Or.inl rfl, e, Or.inr (Or.inl rfl), hde, hw⟩)
  · intro h
    have hall : ∀ᵐ ω ∂iid uniformWeights, ∀ d ∈ S, ∀ e ∈ S, d < e →
        ω ∈ actualBirthSurvival (f d).B (f e).B k → ω ∈ A :=
      (ae_ball_iff hS).mpr fun d _ => (ae_ball_iff hS).mpr fun e _ =>
        ae_all_iff.mpr (h d e)
    filter_upwards [hall] with ω hω hw
    obtain ⟨d, hd, e, he, hde, hbirth⟩ := hw
    exact hω d hd e he hde hbirth

#print axioms markedSurvival_essential_union
#print axioms markedLifetime_measurable
#print axioms markedLifetime_tail
#print axioms markedLifetime_integral
#print axioms markedLifetime_jump_intensity
#print axioms markedSurvival_mesh_ae
end KpzJumpAudit.FiniteLPP
