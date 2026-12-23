module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Counting successful slab tests, pp. 43–44

A fixed-horizon substitute for coin thinning and stopping. If each successful
test has a chance at least 1/2 of extending to a rare global event, then the
expected number of successful tests is at most two. The second moment only
uses pairwise independence, and the extensions need not be independent.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace LPP.LowerTail

variable {Ω ι : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]

private def hits (s : Finset ι) (B : ι → Set Ω) (A : Set Ω) (ω : Ω) : ℝ :=
  ∑ i ∈ s, (B i ∩ A).indicator (fun _ => (1 : ℝ)) ω

private theorem hits_integral (s : Finset ι) (B : ι → Set Ω) {A : Set Ω}
    (hb : ∀ i ∈ s, MeasurableSet (B i)) (ha : MeasurableSet A) :
    Integrable (hits s B A) ν ∧
    (∫ ω, hits s B A ω ∂ν) = ∑ i ∈ s, ν.real (B i ∩ A) := by
  have hi (i) (h : i ∈ s) := (integrable_const (μ := ν) (1 : ℝ)).indicator
    ((hb i h).inter ha)
  refine ⟨integrable_finsetSum _ hi, ?_⟩
  unfold hits
  rw [integral_finsetSum _ hi]
  exact Finset.sum_congr rfl fun i h => by
    rw [integral_indicator_const _ ((hb i h).inter ha), smul_eq_mul, mul_one]

theorem slab_count (s : Finset ι) (B : ι → Set Ω) {G : Set Ω} {u : ℝ}
    (hb : ∀ i ∈ s, MeasurableSet (B i)) (hg : MeasurableSet G)
    (hu : ∀ i ∈ s, ν.real (B i) = u)
    (hind : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ν.real (B i ∩ B j) ≤ u * u)
    (hext : ∀ i ∈ s, u / 2 ≤ ν.real (B i ∩ G)) (hrare : ν.real G ≤ 1/8) :
    (s.card : ℝ) * u ≤ 2 := by
  classical
  let r : ℝ := s.card * u
  let X (ω : Ω) := ∑ j ∈ s, hits s B (B j) ω
  let Y := hits s B G
  let Z := G.indicator (fun _ => (1 : ℝ))
  have hX (j) (hj : j ∈ s) := hits_integral (ν := ν) s B hb (hb j hj)
  have hXi : Integrable X ν := integrable_finsetSum _ fun j hj => (hX j hj).1
  have hXm : (∫ ω, X ω ∂ν) ≤ r * r + r := by
    unfold X
    rw [integral_finsetSum _ (fun j hj => (hX j hj).1)]
    calc
      _ ≤ ∑ j ∈ s, ∑ i ∈ s, (u * u + if i = j then u else 0) := by
        apply Finset.sum_le_sum
        intro j hj
        rw [(hX j hj).2]
        apply Finset.sum_le_sum
        intro i hi
        by_cases hij : i = j
        · subst i
          rw [inter_self, hu j hj, ite_eq_left rfl]
          linarith [mul_self_nonneg u]
        · simpa [hij] using hind i hi j hj hij
      _ = r * r + r := by
        simp [Finset.sum_add_distrib, r, Finset.sum_ite_eq', nsmul_eq_mul]
        ring
  have hY := hits_integral (ν := ν) s B hb hg
  have hYm : r / 2 ≤ ∫ ω, Y ω ∂ν := by
    rw [show Y = hits s B G from rfl, hY.2]
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum hext)
    rw [Finset.sum_const, nsmul_eq_mul, mul_div_assoc]
  have hZi : Integrable Z ν := (integrable_const _).indicator hg
  have hZm : (∫ ω, Z ω ∂ν) ≤ 1/8 := by
    rw [show Z = G.indicator (fun _ => (1 : ℝ)) from rfl,
      integral_indicator_const _ hg, smul_eq_mul, mul_one]
    exact hrare
  have hpoint (ω : Ω) : 4 * r * Y ω ≤ X ω + 4 * r ^ 2 * Z ω := by
    let N := ∑ i ∈ s, (B i).indicator (fun _ => (1 : ℝ)) ω
    have hxs : X ω = N ^ 2 := by
      unfold X hits N
      rw [sq, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : ω ∈ B i <;> by_cases hj : ω ∈ B j <;> simp [Set.indicator, hi, hj]
    rw [hxs]
    by_cases h : ω ∈ G
    · have hy : Y ω = N := by simp [Y, hits, N, Set.indicator, h]
      rw [hy, show Z ω = 1 from indicator_of_mem h _]
      linarith [sq_nonneg (N - 2*r)]
    · simp [Y, hits, Z, Set.indicator, h, sq_nonneg]
  have he := integral_mono (hY.1.const_mul (4*r)) (hXi.add (hZi.const_mul (4*r^2))) hpoint
  rw [integral_add' hXi (hZi.const_mul _), integral_const_mul, integral_const_mul] at he
  change r ≤ 2
  by_contra! h
  have hr : 0 < r := by linarith
  have hy := mul_le_mul_of_nonneg_left hYm (show 0 ≤ 4*r by positivity)
  have hz := mul_le_mul_of_nonneg_left hZm (show 0 ≤ 4*r^2 by positivity)
  change 4 * r * (∫ ω, Y ω ∂ν) ≤ (∫ ω, X ω ∂ν) + 4 * r ^ 2 * (∫ ω, Z ω ∂ν) at he
  linarith only [he, hXm, hy, hz, mul_lt_mul_of_pos_right h hr]

end LPP.LowerTail
