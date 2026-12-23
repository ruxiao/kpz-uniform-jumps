module

public import LPP.LowerTail.ShortMedian
public import LPP.LowerTail.Escape
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A window with positive joint score and terminal mass, pp. 40–41

The closed bad event in Markov's inequality leaves an open score interval.
The escape estimate at the cost scale controls the terminal on this interval.
A half-open integer window contains the strict displacement band and gives
an exact cardinality, including at the smallest possible width.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace LPP.LowerTail
open Shape

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : ℝ} {m : ℤ}

/-- Terminal columns used for the mark in the lower bound of (3.7). -/
def massWindow (μ : Measure ℝ) [IsProbabilityMeasure μ] (p : ℝ) (hm : 0 < m) : Finset ℤ :=
  let j := (firstMin μ p hm : ℤ)
  let w := (width μ p hm : ℤ)
  Finset.Ico (j - 1000000 * w) (j + 1000000 * w)

theorem massWindow_card (μ : Measure ℝ) [IsProbabilityMeasure μ] (p : ℝ) (hm : 0 < m) :
    ((massWindow μ p hm).card : ℝ) = 2000000 * width μ p hm := by
  have he : ((massWindow μ p hm).card : ℤ) = 2000000 * (width μ p hm : ℤ) := by
    dsimp only [massWindow]
    rw [Int.card_Ico_of_le]
    · ring
    · omega
  exact_mod_cast he

theorem mem_massWindow_of_near {hm : 0 < m} {j : ℕ}
    (hj : |(j : ℝ) - firstMin μ p hm| < 1000000 * width μ p hm) :
    (j : ℤ) ∈ massWindow μ p hm := by
  obtain ⟨hl, hu⟩ := abs_lt.mp hj
  have h₁ : (firstMin μ p hm : ℝ) - 1000000 * width μ p hm ≤ (j : ℝ) := by linarith
  have h₂ : (j : ℝ) < (firstMin μ p hm : ℝ) + 1000000 * width μ p hm := by linarith
  refine Finset.mem_Ico.mpr ⟨?_, ?_⟩
  · exact_mod_cast h₁
  · exact_mod_cast h₂

private theorem massWindow_escape_numerical :
    192 * (4 / 1000000 + 1 / Real.sqrt 1000000) ≤ 1 / 4 := by
  have hs : Real.sqrt 1000000 = 1000 := by
    rw [show (1000000 : ℝ) = 1000 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hs]
  norm_num

theorem massWindow_probability (hμ : ConditionB μ) (hp : (∫ x, x ∂μ) < p) (hm : 0 < m) :
    1 / 2 ≤ (iid μ).real {ω | freeScore p (price μ p) hm ω ∈
      Ioo (-4 * freeAbsMean μ p hm) (4 * freeAbsMean μ p hm) ∧
      (freeTerminal p (price μ p) hm ω : ℤ) ∈ massWindow μ p hm} := by
  let q := price μ p
  let d := freeAbsMean μ p hm
  let A := costScale μ p hm
  let U := freeScore p q hm
  let J := freeTerminal p q hm
  let B := {ω | 4 * d ≤ |U ω|}
  let D := {ω | ∃ j : ℕ, 1000000 * width μ p hm ≤ |(j : ℝ) - firstMin μ p hm| ∧
    -(4 * A) ≤ endpointValue ω p q hm (Int.natCast_nonneg j)}
  let G := {ω | U ω ∈ Ioo (-4 * d) (4 * d) ∧ (J ω : ℤ) ∈ massWindow μ p hm}
  have hb : (iid μ).real B ≤ 1 / 4 := by
    have hd : 0 < d := freeAbsMean_pos hμ hp hm
    have ht := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
      (freeScore_spec hμ hp hm).2.1.abs (4 * d)
    apply le_of_mul_le_mul_left _ (show 0 < 4 * d by positivity)
    exact ht.trans_eq (show d = 4 * d * (1 / 4) by ring)
  have hd : (iid μ).real D ≤ 1 / 4 :=
    (escape_bound hμ hp (hm := hm) le_rfl (L := 1000000) (z := 4)
      (by norm_num) (by norm_num)).trans massWindow_escape_numerical
  have he : (iid μ).real univ ≤ (iid μ).real (G ∪ (B ∪ D)) := by
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae
    filter_upwards [freeTerminal_score hμ hp hm] with ω hω
    intro _
    by_cases hB : 4 * d ≤ |U ω|
    · exact Or.inr (Or.inl hB)
    have hs := abs_lt.mp (lt_of_not_ge hB)
    by_cases hj : |(J ω : ℝ) - firstMin μ p hm| < 1000000 * width μ p hm
    · refine Or.inl ⟨?_, mem_massWindow_of_near hj⟩
      rw [neg_mul]
      exact hs
    · refine Or.inr (Or.inr ⟨J ω, le_of_not_gt hj, ?_⟩)
      have ha : d ≤ A := freeAbsMean_le_scale hμ hp hm
      have hu : -(4 * A) ≤ U ω := by linarith only [ha, hs.1]
      exact hu.trans_eq hω
  rw [probReal_univ] at he
  have h := he.trans ((measureReal_union_le _ _).trans
    (add_le_add le_rfl ((measureReal_union_le _ _).trans (add_le_add hb hd))))
  change 1 / 2 ≤ (iid μ).real G
  linarith only [h]

theorem exists_massWindow (hμ : ConditionB μ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (p : ℝ), (∫ x, x ∂μ) < p → ∀ {m : ℤ} (hm : 0 < m),
      ∃ E : Finset ℤ, (E.card : ℝ) ≤ K * width μ p hm ∧
        1 / 2 ≤ (iid μ).real {ω | freeScore p (price μ p) hm ω ∈
          Ioo (-4 * freeAbsMean μ p hm) (4 * freeAbsMean μ p hm) ∧
          (freeTerminal p (price μ p) hm ω : ℤ) ∈ E} := by
  refine ⟨2000000, by norm_num, ?_⟩
  intro p hp m hm
  exact ⟨massWindow μ p hm, (massWindow_card μ p hm).le, massWindow_probability hμ hp hm⟩

end LPP.LowerTail
