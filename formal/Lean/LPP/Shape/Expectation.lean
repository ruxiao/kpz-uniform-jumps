module

public import LPP.Model.Weights
public import Mathlib.Algebra.Order.Monoid.Prod
public import Mathlib.Analysis.Subadditive

/-!
# The expected shape on integer rays

Proved under the original weight assumption (B), pp. 2 and 29 of the
173-page manuscript. Translating a path by a fixed vector preserves its
score after the opposite change of the environment. The product law then
makes the expected score superadditive in the displacement. Fekete's lemma
applied to its negative gives the supremum formula and the limit.

This section concerns expected values. Almost sure convergence and
continuity at the axes on p. 30 require further estimates.
-/

@[expose] public section

open MeasureTheory Filter Topology

noncomputable section

namespace LPP

variable {x y z u v : Site}

theorem Step.add_right (e : Step x y) (z : Site) : Step (x + z) (y + z) := by
  rcases e with rfl | rfl
  · left
    ext <;> simp [east, add_right_comm]
  · right
    ext <;> simp [north, add_right_comm]

/-- Translating the vertices of a directed path by a fixed vector. -/
def Path.shift (z : Site) : {x y : Site} → Path x y → Path (x + z) (y + z)
  | _, _, .nil _ => .nil _
  | _, _, .cons e p => .cons (e.add_right z) (p.shift z)

theorem Path.departure_shift (ω : Site → ℝ) (z : Site) (p : Path x y) :
    (p.shift z).departure ω = p.departure (translate z ω) := by
  induction p with
  | nil => rfl
  | cons e p ih =>
    rw [Path.shift, Path.departure_cons, Path.departure_cons, ih]
    rfl

private theorem passage_translate_le (ω : Site → ℝ) (z : Site) (hxy : x ≤ y) :
    passage (translate z ω) hxy ≤ passage ω (add_le_add hxy (le_refl z)) := by
  obtain ⟨p, hp⟩ := exists_geodesic (translate z ω) hxy
  rw [← hp, ← Path.departure_shift]
  exact (p.shift z).departure_le ω

theorem passage_translate (ω : Site → ℝ) (z : Site) (hxy : x ≤ y) :
    passage (translate z ω) hxy = passage ω (add_le_add hxy (le_refl z)) := by
  refine le_antisymm (passage_translate_le ω z hxy) ?_
  have hinv : translate (-z) (translate z ω) = ω := by
    funext w
    simp [translate]
  simpa only [hinv, add_neg_cancel_right] using
    passage_translate_le (translate z ω) (-z) (add_le_add hxy (le_refl z))

namespace Shape

variable (μ : Measure ℝ) [IsProbabilityMeasure μ]

/-- Expected departure-weight passage between two comparable points. -/
def meanPassage (hxy : x ≤ y) : ℝ := ∫ ω, passage ω hxy ∂iid μ

/-- Expected passage from zero to `n • u`, including the zero-step case. -/
def expected (hu : 0 ≤ u) (n : ℕ) : ℝ := meanPassage μ (nsmul_nonneg hu n)

/-- Shape on the nonnegative integer quadrant, using the supremum formula of §3.1. -/
def g (hu : 0 ≤ u) : ℝ :=
  sSup ((fun n : ℕ ↦ expected μ hu n / n) '' Set.Ici 1)

theorem meanPassage_translate (z : Site) (hxy : x ≤ y) :
    meanPassage μ (add_le_add hxy (le_refl z)) = meanPassage μ hxy := by
  have h := integral_map_of_stronglyMeasurable (iid_translate μ z).measurable
    (μ := iid μ) (measurable_passage hxy).stronglyMeasurable
  rw [(iid_translate μ z).map_eq] at h
  simp_rw [passage_translate] at h
  exact h.symm

variable {μ} (hμ : ConditionB μ)

include hμ

theorem meanPassage_superadditive (hxy : x ≤ y) (hyz : y ≤ z) :
    meanPassage μ hxy + meanPassage μ hyz ≤ meanPassage μ (hxy.trans hyz) := by
  unfold meanPassage
  rw [← integral_add (hμ.integrable_passage hxy) (hμ.integrable_passage hyz)]
  exact integral_mono ((hμ.integrable_passage hxy).add (hμ.integrable_passage hyz))
    (hμ.integrable_passage (hxy.trans hyz)) fun ω ↦ passage_superadditive ω hxy hyz

theorem meanPassage_add (hu : 0 ≤ u) (hv : 0 ≤ v) :
    meanPassage μ hu + meanPassage μ hv ≤ meanPassage μ (add_nonneg hu hv) := by
  have hk : u ≤ v + u := le_add_of_nonneg_left hv
  have he : meanPassage μ hk = meanPassage μ hv := by
    simpa only [zero_add] using meanPassage_translate μ u hv
  have h := meanPassage_superadditive hμ hu hk
  rw [he] at h
  simpa only [add_comm v u] using h

theorem expected_superadditive (hu : 0 ≤ u) (m n : ℕ) :
    expected μ hu m + expected μ hu n ≤ expected μ hu (m + n) := by
  simpa only [expected, add_nsmul] using
    meanPassage_add hμ (nsmul_nonneg hu m) (nsmul_nonneg hu n)

theorem expected_mem_Icc (hu : 0 ≤ u) (n : ℕ) :
    expected μ hu n ∈ Set.Icc (0 : ℝ) ((n : ℝ) * layer u) := by
  let h := nsmul_nonneg hu n
  have hb := hμ.ae_weights.mono fun _ hw ↦ passage_mem_Icc hw h
  constructor
  · exact integral_nonneg_of_ae (hb.mono fun _ hw ↦ hw.1)
  · have hle := integral_mono_ae (hμ.integrable_passage h)
      (integrable_const (((layer (n • u) - layer 0 : ℤ) : ℝ))) (hb.mono fun _ hw ↦ hw.2)
    simpa [expected, meanPassage, layer, nsmul_eq_mul, mul_add] using hle

theorem expected_div_mem_Icc (hu : 0 ≤ u) (n : ℕ) :
    expected μ hu n / n ∈ Set.Icc (0 : ℝ) (layer u) := by
  have hn := expected_mem_Icc hμ hu n
  refine ⟨div_nonneg hn.1 (Nat.cast_nonneg n), ?_⟩
  rcases n.eq_zero_or_pos with rfl | hp
  · have h0 : 0 ≤ layer u := by simpa [layer] using layer_mono hu
    simpa using h0
  · rw [div_le_iff₀ (Nat.cast_pos.mpr hp), mul_comm]
    exact hn.2

private theorem neg_expected_subadditive (hu : 0 ≤ u) :
    Subadditive (fun n : ℕ ↦ -expected μ hu n) := by
  intro m n
  rw [← neg_add]
  exact neg_le_neg (expected_superadditive hμ hu m n)

private theorem bddBelow_neg_expected (hu : 0 ≤ u) :
    BddBelow (Set.range fun n : ℕ ↦ -expected μ hu n / n) := by
  refine ⟨-(layer u : ℝ), ?_⟩
  rintro _ ⟨n, rfl⟩
  simp only [neg_div]
  exact neg_le_neg (expected_div_mem_Icc hμ hu n).2

private theorem neg_expected_lim (hu : 0 ≤ u) :
    (neg_expected_subadditive hμ hu).lim = -g μ hu := by
  rw [Subadditive.lim, g, ← Real.sInf_neg, ← Set.image_neg_eq_neg, Set.image_image]
  simp only [neg_div]

/-- Fekete's lemma gives the limit defining the integer shape on p. 2. -/
theorem expected_tendsto (hu : 0 ≤ u) :
    Tendsto (fun n : ℕ ↦ expected μ hu n / n) atTop (𝓝 (g μ hu)) := by
  have ht := ((neg_expected_subadditive hμ hu).tendsto_lim
    (bddBelow_neg_expected hμ hu)).neg
  simpa only [neg_expected_lim hμ hu, neg_div, neg_neg] using ht

theorem expected_div_le_shape (hu : 0 ≤ u) {n : ℕ} (hn : n ≠ 0) :
    expected μ hu n / n ≤ g μ hu := by
  have h := (neg_expected_subadditive hμ hu).lim_le_div (bddBelow_neg_expected hμ hu) hn
  rwa [neg_expected_lim hμ hu, neg_div, neg_le_neg_iff] at h

theorem shape_isLUB (hu : 0 ≤ u) :
    IsLUB ((fun n : ℕ ↦ expected μ hu n / n) '' Set.Ici 1) (g μ hu) := by
  refine isLUB_csSup ?_ ?_
  · exact ⟨_, 1, Set.self_mem_Ici, rfl⟩
  · refine ⟨(layer u : ℝ), ?_⟩
    rintro _ ⟨n, _, rfl⟩
    exact (expected_div_mem_Icc hμ hu n).2

/-- The same expected limit at every deterministic starting site. -/
theorem expected_tendsto_from (hu : 0 ≤ u) (x : Site) :
    Tendsto (fun n : ℕ ↦
      (∫ ω, passage ω (le_add_of_nonneg_right (nsmul_nonneg hu n) : x ≤ x + n • u) ∂iid μ) / n)
      atTop (𝓝 (g μ hu)) := by
  refine (expected_tendsto hμ hu).congr fun n ↦ ?_
  have h := meanPassage_translate μ x (nsmul_nonneg hu n)
  simpa only [expected, meanPassage, zero_add, add_comm (n • u) x] using
    congrArg (fun t : ℝ ↦ t / n) h.symm

theorem shape_mem_Icc (hu : 0 ≤ u) : g μ hu ∈ Set.Icc (0 : ℝ) (layer u) :=
  isClosed_Icc.mem_of_tendsto (expected_tendsto hμ hu)
    (Eventually.of_forall (expected_div_mem_Icc hμ hu))

theorem shape_zero : g μ (le_refl (0 : Site)) = 0 := by
  have h := shape_mem_Icc hμ (le_refl (0 : Site))
  simpa [layer] using h

theorem shape_add (hu : 0 ≤ u) (hv : 0 ≤ v) :
    g μ hu + g μ hv ≤ g μ (add_nonneg hu hv) := by
  refine le_of_tendsto_of_tendsto' ((expected_tendsto hμ hu).add (expected_tendsto hμ hv))
    (expected_tendsto hμ (add_nonneg hu hv)) fun n ↦ ?_
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
  simpa only [expected, nsmul_add] using
    meanPassage_add hμ (nsmul_nonneg hu n) (nsmul_nonneg hv n)

theorem shape_nsmul (hu : 0 ≤ u) (k : ℕ) :
    g μ (nsmul_nonneg hu k) = k * g μ hu := by
  rcases k.eq_zero_or_pos with rfl | hk
  · simp [shape_zero hμ]
  have ht : Tendsto (fun n : ℕ ↦ n * k) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ Nat.le_mul_of_pos_right n hk) tendsto_id
  have ht' := ((expected_tendsto hμ hu).comp ht).const_mul (k : ℝ)
  refine tendsto_nhds_unique (expected_tendsto hμ (nsmul_nonneg hu k)) (ht'.congr ?_)
  intro n
  simp only [Function.comp_apply, expected, ← mul_nsmul', Nat.cast_mul]
  rw [← div_div, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hk.ne')]

end Shape
end LPP
