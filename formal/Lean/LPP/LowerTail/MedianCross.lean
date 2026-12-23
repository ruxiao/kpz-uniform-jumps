module

public import LPP.LowerTail.MedianCrossing
public import LPP.LowerTail.ShortEscapeMedian
import Mathlib.Tactic.Linarith

/-!
# A connection to any median of the free terminal

Proved, p. 41, (3.13). The probability costs of a low score and of
escape from the window about the cost minimizer are each at most one
eighth. Intersecting with each closed side of any median leaves mass
at least one quarter. The score threshold uses the free absolute
moment, even when it is much smaller than the cost scale.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace LPP.LowerTail
open Shape

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {m r : ℤ} {p q a b : ℝ}
    {y N : ℕ}

private theorem median_numerical :
    192 * (8 / 100000000 + 1 / Real.sqrt 100000000) ≤ 1 / 8 := by
  have hs : Real.sqrt 100000000 = 10000 := by
    rw [show (100000000 : ℝ) = 10000 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hs]
  norm_num

theorem crossing_event_iff (ω : Site → ℝ) (p q : ℝ) (hm : 0 < m) (y N : ℕ) (a : ℝ) :
    a ≤ endpointValue ω p q hm (Int.natCast_nonneg y) + freeStartMax p q hm N ω ↔
      ∃ i : ℕ, i ≤ N ∧ a ≤ endpointValue ω p q hm (Int.natCast_nonneg y) +
        freeScore p q hm (translate (i, 0) ω) := by
  constructor
  · intro h
    obtain ⟨i, hi, he⟩ := freeStartMax_attained p q hm N ω
    exact ⟨i, hi, by rwa [← he]⟩
  · rintro ⟨i, hi, he⟩
    exact he.trans (add_le_add le_rfl (freeScore_le_freeStartMax _ _ _ hi _))

/-- The passage from the crossing estimate on p. 41 to a prescribed
endpoint estimate on p. 42. -/
theorem endpoint_of_crossing (hm : 0 < m)
    (hc : 1 / 16 ≤ (iid μ).real {ω | a ≤ endpointValue ω p q hm (Int.natCast_nonneg y) +
      freeStartMax p q hm N ω})
    (hu : (iid μ).real {ω | b < freeStartMax p q hm N ω} ≤ 1 / 32) :
    1 / 32 ≤ (iid μ).real {ω | a - b ≤ endpointValue ω p q hm (Int.natCast_nonneg y)} := by
  let D := {ω | a - b ≤ endpointValue ω p q hm (Int.natCast_nonneg y)}
  let E := {ω | b < freeStartMax p q hm N ω}
  have h : 1 / 16 ≤ (iid μ).real (D ∪ E) := by
    refine hc.trans (measureReal_mono ?_)
    intro ω hω
    by_cases h' : b < freeStartMax p q hm N ω
    · exact Or.inr h'
    exact Or.inl (sub_le_iff_le_add.mpr (hω.trans (add_le_add le_rfl (le_of_not_gt h'))))
  have he := h.trans ((measureReal_union_le D E).trans (add_le_add le_rfl hu))
  change 1 / 32 ≤ (iid μ).real D
  linarith only [he]

variable (hμ : ConditionB μ) (hp : (∫ x, x ∂μ) < p)
include hμ hp

/-- Localization about the minimum, with a free-score threshold. -/
theorem median_side_near_min (hm : 0 < m) {S : Set ℕ}
    (hS : 1 / 2 ≤ (iid μ).real {ω | freeTerminal p (price μ p) hm ω ∈ S}) :
    1 / 4 ≤ (iid μ).real (reachesScore p (price μ p) hm
      {i | i ∈ S ∧ |(i : ℝ) - firstMin μ p hm| ≤ 100000000 * width μ p hm}
      (-(8 * freeAbsMean μ p hm))) := by
  let q := price μ p
  let d := freeAbsMean μ p hm
  let A := costScale μ p hm
  let U := freeScore p q hm
  let J := freeTerminal p q hm
  let B := {ω | 8 * d ≤ |U ω|}
  let F := {ω | ∃ i : ℕ, 100000000 * width μ p hm ≤ |(i : ℝ) - firstMin μ p hm| ∧
    -(8 * A) ≤ endpointValue ω p q hm (Int.natCast_nonneg i)}
  let G := reachesScore p q hm
    {i | i ∈ S ∧ |(i : ℝ) - firstMin μ p hm| ≤ 100000000 * width μ p hm} (-(8 * d))
  have hb : (iid μ).real B ≤ 1 / 8 := by
    have hd : 0 < d := freeAbsMean_pos hμ hp hm
    have ht := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
      (freeScore_spec hμ hp hm).2.1.abs (8 * d)
    apply le_of_mul_le_mul_left _ (show 0 < 8 * d by positivity)
    exact ht.trans_eq (show d = 8 * d * (1 / 8) by ring)
  have hf : (iid μ).real F ≤ 1 / 8 :=
    (escape_bound hμ hp (hm := hm) le_rfl (L := 100000000) (z := 8)
      (by norm_num) (by norm_num)).trans median_numerical
  have he : (iid μ).real {ω | J ω ∈ S} ≤ (iid μ).real (G ∪ (B ∪ F)) := by
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae
    filter_upwards [freeTerminal_score hμ hp hm] with ω hω
    intro hj
    by_cases hB : 8 * d ≤ |U ω|
    · exact Or.inr (Or.inl hB)
    have hs := (abs_lt.mp (lt_of_not_ge hB)).1.le
    by_cases ht : |(J ω : ℝ) - firstMin μ p hm| ≤ 100000000 * width μ p hm
    · exact Or.inl ⟨J ω, ⟨hj, ht⟩, hs.trans_eq hω⟩
    · have ha : d ≤ A := freeAbsMean_le_scale hμ hp hm
      have hu : -(8 * A) ≤ U ω := by linarith only [hs, ha]
      exact Or.inr (Or.inr ⟨J ω, (lt_of_not_ge ht).le, hu.trans_eq hω⟩)
  have h := hS.trans (he.trans ((measureReal_union_le G _).trans
    (add_le_add le_rfl ((measureReal_union_le B F).trans (add_le_add hb hf)))))
  change 1 / 4 ≤ (iid μ).real G
  linarith only [h]

theorem median_near_min (hm : 0 < m)
    (hl : 1 / 2 ≤ (iid μ).real {ω | freeTerminal p (price μ p) hm ω ≤ y})
    (hr : 1 / 2 ≤ (iid μ).real {ω | y ≤ freeTerminal p (price μ p) hm ω}) :
    |(y : ℝ) - firstMin μ p hm| ≤ 100000000 * width μ p hm := by
  have h (S : Set ℕ) (hs : 1 / 2 ≤ (iid μ).real {ω | freeTerminal p (price μ p) hm ω ∈ S}) :
      ∃ i ∈ S, |(i : ℝ) - firstMin μ p hm| ≤ 100000000 * width μ p hm := by
    have hu := median_side_near_min hμ hp hm hs
    by_contra hn
    have he : {i | i ∈ S ∧ |(i : ℝ) - firstMin μ p hm| ≤ 100000000 * width μ p hm} = ∅ :=
      eq_empty_of_forall_notMem fun i hi ↦ hn ⟨i, hi⟩
    rw [he] at hu
    norm_num [reachesScore] at hu
  obtain ⟨i, hi, hi'⟩ := h (Iic y) hl
  obtain ⟨k, hk, hk'⟩ := h (Ici y) hr
  have hi'' : (i : ℝ) ≤ y := Nat.cast_le.mpr hi
  have hk'' : (y : ℝ) ≤ k := Nat.cast_le.mpr hk
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp hi').1, (abs_le.mp hk').2, hi'', hk'']

theorem median_sides (hm : 0 < m)
    (hl : 1 / 2 ≤ (iid μ).real {ω | freeTerminal p (price μ p) hm ω ≤ y})
    (hr : 1 / 2 ≤ (iid μ).real {ω | y ≤ freeTerminal p (price μ p) hm ω}) :
    1 / 4 ≤ (iid μ).real (reachesScore p (price μ p) hm
      {i | i ≤ y ∧ |(i : ℝ) - y| ≤ 200000000 * width μ p hm} (-(8 * freeAbsMean μ p hm))) ∧
    1 / 4 ≤ (iid μ).real (reachesScore p (price μ p) hm
      {i | y ≤ i ∧ |(i : ℝ) - y| ≤ 200000000 * width μ p hm} (-(8 * freeAbsMean μ p hm))) := by
  have hy := median_near_min hμ hp hm hl hr
  have h (S : Set ℕ) (hs : 1 / 2 ≤ (iid μ).real {ω | freeTerminal p (price μ p) hm ω ∈ S}) :
      1 / 4 ≤ (iid μ).real (reachesScore p (price μ p) hm
        {i | i ∈ S ∧ |(i : ℝ) - y| ≤ 200000000 * width μ p hm} (-(8 * freeAbsMean μ p hm))) := by
    refine (median_side_near_min hμ hp hm hs).trans (measureReal_mono ?_)
    rintro ω ⟨i, ⟨hi, hi'⟩, he⟩
    refine ⟨i, ⟨hi, ?_⟩, he⟩
    rw [abs_le]
    constructor <;> linarith only [(abs_le.mp hi').1, (abs_le.mp hi').2,
      (abs_le.mp hy).1, (abs_le.mp hy).2]
  exact ⟨h (Iic y) hl, h (Ici y) hr⟩

theorem median_cross_of_sides (hm : 0 < m) (hr : 0 < r)
    (hl : 1 / 4 ≤ (iid μ).real (reachesScore p (price μ p) hr
      {i | i ≤ y ∧ |(i : ℝ) - y| ≤ 200000000 * width μ p hm} a))
    (hu : 1 / 4 ≤ (iid μ).real (reachesScore p (price μ p) hr
      {i | y ≤ i ∧ |(i : ℝ) - y| ≤ 200000000 * width μ p hm} a)) :
    1 / 16 ≤ (iid μ).real {ω | 2 * a ≤
      endpointValue ω p (price μ p) hr (Int.natCast_nonneg y) +
        freeStartMax p (price μ p) hr (200000000 * width μ p hm) ω} := by
  refine localized_crossing hμ hp hr ?_ ?_ hl hu
  · rintro i ⟨hi, hi'⟩
    refine ⟨hi, ?_⟩
    have h : (y : ℝ) ≤ i + 200000000 * width μ p hm := by
      linarith only [(abs_le.mp hi').1]
    exact Nat.sub_le_iff_le_add'.mpr (by exact_mod_cast h)
  · exact fun _ h ↦ h.1

/-- The shorter connection used before applying (3.6) on p. 42. -/
theorem short_median_cross (hm : 0 < m) (hr : 0 < r) (hrm : r < m) :
    1 / 16 ≤ (iid μ).real {ω | 2 * (-(128 * costScale μ p hm)) ≤
      endpointValue ω p (price μ p) hr (Int.natCast_nonneg (freeMedian μ p hr)) +
        freeStartMax p (price μ p) hr (200000000 * width μ p hm) ω} := by
  obtain ⟨hl, hu⟩ := short_escape_median_sides hμ hp hm hr hrm
  exact median_cross_of_sides hμ hp hm hr hl hu

/-- Formula (3.13), for every nonnegative integer median. -/
theorem median_cross (hm : 0 < m)
    (hl : 1 / 2 ≤ (iid μ).real {ω | freeTerminal p (price μ p) hm ω ≤ y})
    (hr : 1 / 2 ≤ (iid μ).real {ω | y ≤ freeTerminal p (price μ p) hm ω}) :
    1 / 16 ≤ (iid μ).real {ω | -(16 * freeAbsMean μ p hm) ≤
      endpointValue ω p (price μ p) hm (Int.natCast_nonneg y) +
        freeStartMax p (price μ p) hm (200000000 * width μ p hm) ω} := by
  obtain ⟨hl', hr'⟩ := median_sides hμ hp hm hl hr
  rw [show -(16 * freeAbsMean μ p hm) = 2 * (-(8 * freeAbsMean μ p hm)) by ring]
  exact median_cross_of_sides hμ hp hm hm hl' hr'

theorem freeMedian_cross (hm : 0 < m) :
    1 / 16 ≤ (iid μ).real {ω | -(16 * freeAbsMean μ p hm) ≤
      endpointValue ω p (price μ p) hm (Int.natCast_nonneg (freeMedian μ p hm)) +
        freeStartMax p (price μ p) hm (200000000 * width μ p hm) ω} :=
  median_cross hμ hp hm (freeMedian_spec μ p hm).1 (freeMedian_spec μ p hm).2

/-- An integer median is necessarily nonnegative, hence reachable. -/
theorem integer_median_cross (hm : 0 < m) {k : ℤ}
    (hl : 1 / 2 ≤ (iid μ).real {ω | (freeTerminal p (price μ p) hm ω : ℤ) ≤ k})
    (hr : 1 / 2 ≤ (iid μ).real {ω | k ≤ (freeTerminal p (price μ p) hm ω : ℤ)}) :
    ∃ hk : 0 ≤ k, 1 / 16 ≤ (iid μ).real {ω | -(16 * freeAbsMean μ p hm) ≤
      endpointValue ω p (price μ p) hm hk +
        freeStartMax p (price μ p) hm (200000000 * width μ p hm) ω} := by
  have hk : 0 ≤ k := by
    by_contra hn
    have he : {ω | (freeTerminal p (price μ p) hm ω : ℤ) ≤ k} = ∅ :=
      eq_empty_of_forall_notMem fun ω hω ↦ hn ((Int.natCast_nonneg _).trans hω)
    rw [he] at hl
    norm_num at hl
  lift k to ℕ using hk
  refine ⟨Int.natCast_nonneg k, median_cross hμ hp hm ?_ ?_⟩
  · simpa using hl
  · simpa using hr

end LPP.LowerTail
