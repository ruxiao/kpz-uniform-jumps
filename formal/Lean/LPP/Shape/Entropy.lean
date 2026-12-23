module

public import LPP.Shape.EntropyCount
public import LPP.Shape.EntropyPath
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The entropy estimate at both axes

Proved under (B), pp. 29–30. The exponential of the expected passage is
bounded by the sum of the exponential moments over fixed paths. The
one-path bound and the cardinality estimate give the error per step
`√(binEntropy v / 2)`, which is continuous and zero at both endpoints.
The same bound passes to the integer shape by the supremum formula.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real

noncomputable section

namespace LPP.Shape

variable {x y u : Site} {μ : Measure ℝ} [IsProbabilityMeasure μ]

private theorem optimize_entropy {n m L H : ℝ} (hn : 0 < n)
    (h : ∀ t : ℝ, t * (L - n * m) ≤ n * H + n * t ^ 2 / 8) :
    L ≤ n * (m + √(H / 2)) := by
  rw [mul_comm n, ← div_le_iff₀ hn, add_comm m, ← sub_le_iff_le_add]
  apply le_sqrt_of_sq_le
  have h' := h (4 * (L / n - m))
  field_simp at h' ⊢
  linarith only [h']

variable (hμ : ConditionB μ)

include hμ

/-- Jensen's inequality and the sum over paths. We use the supporting
line to the exponential at the expected passage. -/
private theorem exp_meanPassage_le (h : x ≤ y) (t : ℝ) :
    let n := ((layer y - layer x : ℤ) : ℝ)
    exp (t * (meanPassage μ h - n * (∫ r, r ∂μ))) ≤
      Nat.card (Path x y) * exp (n * t ^ 2 / 8) := by
  classical
  let := Fintype.ofFinite (Path x y)
  let n := ((layer y - layer x : ℤ) : ℝ)
  let m := ∫ r, r ∂μ
  let L := meanPassage μ h
  let A := exp (t * (L - n * m))
  let S (p : Path x y) (ω : Site → ℝ) := exp (t * (p.departure ω - n * m))
  have hS (p : Path x y) : Integrable (S p) (iid μ) :=
    (p.subgaussian_departure hμ).integrable_exp_mul t
  have hE (p : Path x y) : (∫ ω, S p ω ∂iid μ) ≤ exp (n * t ^ 2 / 8) := by
    refine ((p.subgaussian_departure hμ).mgf_le t).trans_eq ?_
    congr 1
    unfold n
    rw [← p.length_eq]
    push_cast
    ring
  have hL : Integrable (fun ω ↦ passage ω h - L) (iid μ) := (hμ.integrable_passage h).sub (integrable_const L)
  calc
    A = ∫ ω, (t * (passage ω h - L) + 1) * A ∂iid μ := by
      rw [integral_mul_const, integral_add (hL.const_mul t) (integrable_const _),
        integral_const_mul, integral_sub (hμ.integrable_passage h) (integrable_const _)]
      simp [L, meanPassage]
    _ ≤ ∫ ω, ∑ p : Path x y, S p ω ∂iid μ := by
      refine integral_mono (((hL.const_mul t).add (integrable_const _)).mul_const A)
        (integrable_finsetSum _ (fun p _ ↦ hS p)) fun ω ↦ ?_
      obtain ⟨p, hp⟩ := exists_geodesic ω h
      calc
        _ ≤ exp (t * (passage ω h - L)) * A :=
          mul_le_mul_of_nonneg_right (add_one_le_exp _) (exp_pos _).le
        _ = S p ω := by
          unfold S A
          rw [← exp_add, hp]
          congr 1
          ring
        _ ≤ ∑ q : Path x y, S q ω :=
          Finset.single_le_sum (f := fun q ↦ S q ω)
            (fun _ _ ↦ (exp_pos _).le) (Finset.mem_univ p)
    _ ≤ ∑ _ : Path x y, exp (n * t ^ 2 / 8) := by
      rw [integral_finsetSum _ (fun p _ ↦ hS p)]
      exact Finset.sum_le_sum fun p _ ↦ hE p
    _ = _ := by simp [Nat.card_eq_fintype_card, n]

/-- The finite-volume entropy bound on p. 29. -/
theorem meanPassage_entropy (h : x ≤ y) (hn : 0 < layer y - layer x) :
    let n := ((layer y - layer x : ℤ) : ℝ)
    let v := ((y.1 - x.1 : ℤ) : ℝ) / n
    meanPassage μ h ≤ n * ((∫ r, r ∂μ) + √(binEntropy v / 2)) := by
  apply optimize_entropy (Int.cast_pos.mpr hn)
  intro t
  rw [← exp_le_exp, exp_add]
  exact (exp_meanPassage_le hμ h t).trans
    (mul_le_mul_of_nonneg_right (Path.card_le_exp_binEntropy h hn) (exp_pos _).le)

/-- The entropy bound on rays follows with the same constant at every scale. -/
theorem shape_entropy (hu : 0 ≤ u) (hn : 0 < layer u) :
    g μ hu / (layer u : ℝ) ≤
      (∫ r, r ∂μ) + √(binEntropy ((u.1 : ℝ) / (layer u : ℝ)) / 2) := by
  rw [div_le_iff₀ (Int.cast_pos.mpr hn)]
  apply (shape_isLUB hμ hu).2
  rintro _ ⟨k, hk, rfl⟩
  have hk' : 0 < k := hk
  have hkℝ : 0 < (k : ℝ) := Nat.cast_pos.mpr hk'
  have he : layer (k • u) - layer 0 = (k : ℤ) * layer u := by
    simp [layer, nsmul_eq_mul, mul_add]
  have hl : 0 < layer (k • u) - layer 0 := by
    rw [he]
    exact mul_pos (by exact_mod_cast hk') hn
  have hv : (((k • u).1 - (0 : Site).1 : ℤ) : ℝ) / ((layer (k • u) - layer 0 : ℤ) : ℝ) =
      (u.1 : ℝ) / (layer u : ℝ) := by
    rw [he]
    simp [nsmul_eq_mul, mul_div_mul_left _ _ hkℝ.ne']
  have h := meanPassage_entropy hμ (nsmul_nonneg hu k) hl
  dsimp only at h
  rw [hv, he, Int.cast_mul, Int.cast_natCast] at h
  rw [div_le_iff₀ hkℝ]
  exact h.trans_eq (by ring)

/-- A continuous upper error on the unit simplex that vanishes at both axes. -/
theorem entropy_bound :
    ∃ H : ℝ → ℝ, ContinuousOn H (Set.Icc 0 1) ∧ H 0 = 0 ∧ H 1 = 0 ∧
      ∀ (u : Site) (hu : 0 ≤ u), 0 < layer u →
        g μ hu / (layer u : ℝ) ≤ (∫ x, x ∂μ) + H ((u.1 : ℝ) / (layer u : ℝ)) := by
  refine ⟨fun v ↦ √(binEntropy v / 2), ?_, by simp, by simp, fun _ ↦ shape_entropy hμ⟩
  exact (binEntropy_continuous.div_const 2).sqrt.continuousOn

/-- Exact values of the shape on both axes, including the origin. -/
theorem shape_axis (hu : 0 ≤ u) (ha : u.1 = 0 ∨ u.2 = 0) :
    g μ hu = (layer u : ℝ) * (∫ x, x ∂μ) := by
  refine le_antisymm ?_ (mean_le_shape hμ hu)
  have hn : 0 ≤ layer u := by simpa [layer] using layer_mono hu
  rcases hn.eq_or_lt with hn | hn
  · simpa [← hn] using (shape_mem_Icc hμ hu).2
  have h := shape_entropy hμ hu hn
  have he : binEntropy ((u.1 : ℝ) / (layer u : ℝ)) = 0 := by
    rcases ha with ha | ha
    · simp [ha]
    · have hs : u.1 = layer u := by simp [layer, ha]
      rw [hs, div_self (Int.cast_pos.mpr hn).ne', binEntropy_one]
  rw [he, zero_div, sqrt_zero, add_zero, div_le_iff₀ (Int.cast_pos.mpr hn), mul_comm] at h
  exact h

end LPP.Shape
