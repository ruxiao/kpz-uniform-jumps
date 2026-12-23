module

public import LPP.LowerTail.ShortMedian
public import LPP.LowerTail.Escape
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Escape for connections of shorter duration, p. 41

Integrate the full escape event over the appended slab first. In each
section a witness in the lower slab determines the starting column and
which side of the upper median to use. Either choice succeeds with
probability at least one quarter.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set

namespace LPP.LowerTail
open Shape

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {m r l : ℤ} {p q B L η : ℝ}

private theorem le_prod_measureReal_of_sections {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} [IsProbabilityMeasure ν] {A : Set Ω} {D : Set (Ω × Ω)}
    {b : ℝ} (ha : MeasurableSet A) (hd : MeasurableSet D)
    (hs : ∀ ω ∈ A, b ≤ ν.real (Prod.mk ω ⁻¹' D)) :
    ν.real A * b ≤ (ν.prod ν).real D := by
  have hi : Integrable (D.indicator (fun _ => (1 : ℝ))) (ν.prod ν) :=
    (integrable_const _).indicator hd
  have he (ω : Ω) : (∫ z, D.indicator (fun _ => (1 : ℝ)) (ω, z) ∂ν) =
      ν.real (Prod.mk ω ⁻¹' D) := by
    have hf (z : Ω) : D.indicator (fun _ => (1 : ℝ)) (ω, z) =
        (Prod.mk ω ⁻¹' D).indicator (fun _ => (1 : ℝ)) z :=
      (indicator_comp_right (Prod.mk ω) (s := D) (g := fun _ => (1 : ℝ)) (x := z)).symm
    simp_rw [hf]
    rw [integral_indicator_const _ (hd.preimage measurable_prodMk_left), smul_eq_mul, mul_one]
  calc
    _ = ∫ ω, A.indicator (fun _ => b) ω ∂ν := by
      rw [integral_indicator_const _ ha, smul_eq_mul]
    _ ≤ ∫ ω, ∫ z, D.indicator (fun _ => (1 : ℝ)) (ω, z) ∂ν ∂ν := by
      refine integral_mono ((integrable_const _).indicator ha) hi.integral_prod_left fun ω => ?_
      rw [he]
      by_cases hω : ω ∈ A
      · rw [indicator_of_mem hω]
        exact hs ω hω
      · rw [indicator_of_notMem hω]
        exact measureReal_nonneg
    _ = _ := by
      rw [← integral_prod _ hi, integral_indicator_const _ hd, smul_eq_mul, mul_one]

/-- Append a connection in an independent slab to any successful first
piece. The allowed appended displacements can depend on that piece. -/
theorem reachesScore_append (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hr : 0 < r) (hl : 0 < l) {S U : Set ℕ} {a b δ : ℝ}
    (ht : ∀ i ∈ S, ∃ T : Set ℕ, δ ≤ (iid μ).real (reachesScore p q hl T b) ∧
      ∀ k ∈ T, i + k ∈ U) :
    (iid μ).real (reachesScore p q hr S a) * δ ≤
      (iid μ).real (reachesScore p q (add_pos hr hl) U (a + b)) := by
  have hu := measurableSet_reachesScore p q (add_pos hr hl) U (a + b)
  rw [← (joinRows_preserving μ r).measureReal_preimage hu.nullMeasurableSet]
  apply le_prod_measureReal_of_sections (measurableSet_reachesScore ..)
    (hu.preimage (joinRows_preserving μ r).measurable)
  rintro ω ⟨i, hi, ha⟩
  obtain ⟨T, hT, hU⟩ := ht i hi
  rw [← (iid_translate μ (i, r)).measureReal_preimage
    (measurableSet_reachesScore _ _ _ _ _).nullMeasurableSet] at hT
  refine hT.trans (measureReal_mono ?_)
  rintro z ⟨k, hk, hb⟩
  exact ⟨i + k, hU k hk, (add_le_add ha hb).trans (endpoint_joinRows ω z p q hr hl i k)⟩

/-- The center `c_r = j_m - k_{m-r}` may be negative. -/
def shortCenter (μ : Measure ℝ) [IsProbabilityMeasure μ] (p : ℝ)
    (hm : 0 < m) (hrm : r < m) : ℤ :=
  (firstMin μ p hm : ℤ) - freeMedian μ p (sub_pos.mpr hrm)

/-- An explicit short-duration estimate, uniform in the label and both heights. -/
theorem short_escape_bound (hμ : ConditionB μ) (hp : (∫ x, x ∂μ) < p)
    (hm : 0 < m) (hr : 0 < r) (hrm : r < m) (hB : 0 ≤ B) (hL : 1 ≤ L) :
    (iid μ).real (reachesScore p (price μ p) hr
      {i | L * width μ p hm ≤ |(i : ℝ) - shortCenter μ p hm hrm|}
      (-(B * costScale μ p hm))) ≤
      768 * ((B + 64) / L + 1 / Real.sqrt L) := by
  obtain ⟨l, hl, rfl⟩ : ∃ l : ℤ, 0 < l ∧ m = r + l :=
    ⟨m - r, sub_pos.mpr hrm, by omega⟩
  let A := costScale μ p hm
  let R := L * (width μ p hm : ℝ)
  let M := freeMedian μ p hl
  let j := firstMin μ p hm
  let S := {i : ℕ | R ≤ |(i : ℝ) - shortCenter μ p hm hrm|}
  let U := {k : ℕ | R ≤ |(k : ℝ) - j|}
  have hc : (shortCenter μ p hm hrm : ℝ) = (j : ℝ) - M := by
    simp only [shortCenter, Int.cast_sub, Int.cast_natCast, add_sub_cancel_left, j, M]
  obtain ⟨hleft, hright⟩ := short_reachesScore_median hμ hp hm hl (by omega)
  have ht (i : ℕ) (hi : i ∈ S) :
      ∃ T : Set ℕ, 1 / 4 ≤ (iid μ).real (reachesScore p (price μ p) hl T (-(64 * A))) ∧
        ∀ k ∈ T, i + k ∈ U := by
    change R ≤ |(i : ℝ) - shortCenter μ p hm hrm| at hi
    rw [hc] at hi
    rcases le_abs.mp hi with hi | hi
    · refine ⟨Ici M, hright, ?_⟩
      intro k hk
      have hmk : (M : ℝ) ≤ k := Nat.cast_le.mpr hk
      change R ≤ |((i + k : ℕ) : ℝ) - j|
      rw [Nat.cast_add]
      exact le_abs.mpr (Or.inl (by linarith only [hi, hmk]))
    · refine ⟨Iic M, hleft, ?_⟩
      intro k hk
      have hkm : (k : ℝ) ≤ M := Nat.cast_le.mpr hk
      change R ≤ |((i + k : ℕ) : ℝ) - j|
      rw [Nat.cast_add]
      exact le_abs.mpr (Or.inr (by linarith only [hi, hkm]))
  have h := reachesScore_append μ hr hl (a := -(B * A)) ht
  rw [show -(B * A) + -(64 * A) = -((B + 64) * A) by ring] at h
  have hu := escape_bound hμ hp (hm := hm) le_rfl hL (z := B + 64) (by linarith only [hB])
  have hv := h.trans hu
  linarith only [hv]

/-- The display following (3.12) for `r < m`. -/
theorem exists_short_escape (hμ : ConditionB μ) (hB : 0 ≤ B) (hη : 0 < η) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (p : ℝ), (∫ x, x ∂μ) < p → ∀ {m r : ℤ}
      (hm : 0 < m) (hr : 0 < r) (hrm : r < m),
      (iid μ).real (reachesScore p (price μ p) hr
        {i | C * width μ p hm < |(i : ℝ) - shortCenter μ p hm hrm|}
        (-(B * costScale μ p hm))) ≤ η := by
  have ht : Tendsto (fun L : ℝ => 768 * ((B + 64) / L + 1 / Real.sqrt L)) atTop (𝓝 0) := by
    simpa only [add_zero, mul_zero, id_eq] using
      (tendsto_const_nhds (x := (768 : ℝ))).mul
        (((tendsto_const_nhds (x := B + 64)).div_atTop tendsto_id).add
          ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop Real.tendsto_sqrt_atTop))
  obtain ⟨L, hL, h⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    (ht.eventually (gt_mem_nhds hη))).exists
  refine ⟨L, hL, ?_⟩
  intro p hp m r hm hr hrm
  refine le_trans (measureReal_mono ?_) ((short_escape_bound hμ hp hm hr hrm hB hL).trans h.le)
  rintro ω ⟨i, hi, hs⟩
  change L * width μ p hm < |(i : ℝ) - shortCenter μ p hm hrm| at hi
  exact ⟨i, hi.le, hs⟩

end LPP.LowerTail
