module

public import LPP.LowerTail.ScalesRegular
public import LPP.LowerTail.ScalesAdd
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Connections with displacement in the enlarged band, pp. 43–44

The band at height m has w lattice points. Allowing the first point
immediately to its right adds at most p to the cost. The resulting
closed integer interval is convenient for concatenating K slabs.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace LPP.LowerTail
open Shape

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p p₁ A V : ℝ} {m : ℤ} {j K : ℕ}

/-- Smallest displacement in the cost band. -/
def bandLeft (μ : Measure ℝ) [IsProbabilityMeasure μ] (p : ℝ) (hm : 0 < m) (A : ℝ) :=
  sInf (costBand μ p hm A)

/-- Center of the interval including one additional point. -/
def outerMidpoint (μ : Measure ℝ) [IsProbabilityMeasure μ] (p : ℝ) (hm : 0 < m) (A : ℝ) : ℝ :=
  bandLeft μ p hm A + (widthAt μ p hm A : ℝ) / 2

theorem split_band_sum {l u K j : ℕ} (hlu : l ≤ u)
    (hl : (K + 1) * l ≤ j) (hu : j ≤ (K + 1) * u) :
    ∃ i t : ℕ, j = i + t ∧ K * l ≤ i ∧ i ≤ K * u ∧ l ≤ t ∧ t ≤ u := by
  rw [Nat.succ_mul] at hl hu
  have h := Nat.mul_le_mul_left K hlu
  exact ⟨min (K * u) (j - l), j - min (K * u) (j - l), by omega, by omega, by omega,
    by omega, by omega⟩

variable (hμ : ConditionB μ) (hp : (∫ t, t ∂μ) < p)

include hμ hp

theorem widthAt_mono (hm : 0 < m) (hAV : A ≤ V) : widthAt μ p hm A ≤ widthAt μ p hm V :=
  ncard_le_ncard (fun _ h ↦ le_trans h (mul_le_mul_of_nonneg_left hAV (by norm_num)))
    (costBand_finite hμ hp hm V)

theorem costBand_eq_Ico {hm : 0 < m} (hA : costScale μ p hm ≤ A) :
    costBand μ p hm A = Ico (bandLeft μ p hm A) (bandLeft μ p hm A + widthAt μ p hm A) := by
  obtain ⟨l, u, hlu, he, hw⟩ := costBand_interval hμ hp hA
  have hl : bandLeft μ p hm A = l := by
    rw [bandLeft, he]
    exact (isLeast_Icc hlu).csInf_eq
  rw [he, hl, hw]
  ext i
  simp only [mem_Icc, mem_Ico]
  omega

/-- The extra point costs at most one horizontal price. -/
theorem endpointCost_bandLeft {hm : 0 < m} (hA : costScale μ p hm ≤ A)
    (hl : bandLeft μ p hm A ≤ j) (hu : j ≤ bandLeft μ p hm A + widthAt μ p hm A) :
    endpointCost μ p hm j ≤ 2 * A + p := by
  have hb (i : ℕ) (hi : bandLeft μ p hm A ≤ i)
      (hi' : i < bandLeft μ p hm A + widthAt μ p hm A) : endpointCost μ p hm i ≤ 2 * A :=
    show i ∈ costBand μ p hm A by rw [costBand_eq_Ico hμ hp hA]; exact ⟨hi, hi'⟩
  rcases hu.eq_or_lt with he | he
  · have hw := widthAt_pos hμ hp hA
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = k + 1 := ⟨j - 1, by omega⟩
    exact (endpointCost_succ_le hμ p hm k).trans
      (add_le_add (hb k (by omega) (by omega)) le_rfl)
  · exact (hb j hl he).trans (le_add_of_nonneg_right (label_pos hμ hp).le)

theorem endpointCost_bandLeft_uniform {hm : 0 < m} (hA : costScale μ p hm ≤ A) (hp₁ : p ≤ p₁)
    (hl : bandLeft μ p hm A ≤ j) (hu : j ≤ bandLeft μ p hm A + widthAt μ p hm A) :
    endpointCost μ p hm j ≤ (2 + p₁ / weightSpread μ) * A := by
  have hδ := weightSpread_pos hμ
  have he := mul_le_mul_of_nonneg_left ((costScale_lower hμ hp hm).2.trans hA)
    (div_nonneg ((label_pos hμ hp).le.trans hp₁) hδ.le)
  rw [div_mul_cancel₀ _ hδ.ne'] at he
  rw [add_mul]
  exact (endpointCost_bandLeft hμ hp hA hl hu).trans (add_le_add le_rfl (hp₁.trans he))

/-- The loss bound at the beginning of the proof of (3.18), uniform in m,
A, the displacement and all labels at most p₁ above the mean. -/
theorem endpoint_loss_bandLeft {hm : 0 < m} (hA : costScale μ p hm ≤ A) (hp₁ : p ≤ p₁)
    (hl : bandLeft μ p hm A ≤ j) (hu : j ≤ bandLeft μ p hm A + widthAt μ p hm A) :
    (∫ ω, (endpointValue ω p (price μ p) hm (Int.natCast_nonneg j))⁻ ∂iid μ) ≤
      (3 + p₁ / weightSpread μ) * A := by
  refine (endpoint_loss_le hμ hp hm j).trans ?_
  linarith only [endpointCost_bandLeft_uniform hμ hp hA hp₁ hl hu,
    (freeAbsMean_le_scale hμ hp hm).trans hA]

omit hp in
theorem endpointCost_band_sum (p : ℝ) (hm : 0 < m) {l u : ℕ} {H : ℝ} (hlu : l ≤ u)
    (hh : ∀ j : ℕ, l ≤ j → j ≤ u → endpointCost μ p hm j ≤ H)
    (hK : 0 < K) (hl : K * l ≤ j) (hu : j ≤ K * u) :
    endpointCost μ p (mul_pos (Int.natCast_pos.mpr hK) hm) j ≤ K * H := by
  induction K, hK using Nat.le_induction generalizing j with
  | base =>
    simp at hl hu
    simpa using hh j hl hu
  | succ K hK ih =>
    obtain ⟨i, t, rfl, hi, hi', ht, ht'⟩ := split_band_sum hlu hl hu
    have he := (endpointCost_add hμ p (mul_pos (Int.natCast_pos.mpr hK) hm) hm i t).trans
      (add_le_add (ih hi hi') (hh t ht ht'))
    simpa only [Nat.cast_succ, add_mul, one_mul] using he

theorem endpointCost_outer_slabs {hm : 0 < m} (hA : costScale μ p hm ≤ A) (hp₁ : p ≤ p₁)
    (hK : 0 < K) (hl : K * bandLeft μ p hm A ≤ j)
    (hu : j ≤ K * (bandLeft μ p hm A + widthAt μ p hm A)) :
    endpointCost μ p (mul_pos (Int.natCast_pos.mpr hK) hm) j ≤
      K * ((2 + p₁ / weightSpread μ) * A) :=
  endpointCost_band_sum hμ p hm (Nat.le_add_right _ _)
    (fun _ h h' ↦ endpointCost_bandLeft_uniform hμ hp hA hp₁ h h') hK hl hu

end LPP.LowerTail

