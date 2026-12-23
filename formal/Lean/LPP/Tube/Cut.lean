module

public import LPP.Tube.CutBounds

/-!
# The factorization for successive crossings, pp. 46–47

For each sign list there are deterministic families of crossing candidates.
The final factor is one if there is no remainder. Both real and extended
nonnegative real versions of the bound are provided.
-/

@[expose] public section
noncomputable section
open Set

namespace LPP.Tube

variable {m : ℤ} {ν γ D C₀ : ℝ} {w : ℕ} {x y : Site}
  {a : Path x y} {ss : List Bool} {l : List Piece} {r : Option Piece} {p q B ξ : ℝ}

private theorem exp_mul_sum (ξ : ℝ) (l : List Piece) (f : Piece → ℝ) :
    Real.exp (ξ * (l.map f).sum) = (l.map fun a => Real.exp (ξ * f a)).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, mul_add, Real.exp_add, ih, List.prod_cons]

private theorem ofReal_exp_mul_sum (ξ : ℝ) (l : List Piece) (f : Piece → ℝ) :
    ENNReal.ofReal (Real.exp (ξ * (l.map f).sum)) =
      (l.map fun a => ENNReal.ofReal (Real.exp (ξ * f a))).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, mul_add, Real.exp_add, List.prod_cons]
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ih]

theorem Cuts.exp_le (h : Cuts m ν D w C₀ γ a ss l r) (ω : Site → ℝ)
    (hB : |p - q| ≤ B) (hξ : 0 ≤ ξ) :
    Real.exp (ξ * a.rowScore ω p q) ≤
      (l.map fun b => Real.exp (ξ * (b.score ω p q + B))).prod *
      (r.toList.map fun b => Real.exp (ξ * b.score ω p q)).prod := by
  refine (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (h.score_le ω hB) hξ)).trans_eq ?_
  rw [mul_add, Real.exp_add, exp_mul_sum, exp_mul_sum]

theorem Cuts.ofReal_exp_le (h : Cuts m ν D w C₀ γ a ss l r) (ω : Site → ℝ)
    (hB : |p - q| ≤ B) (hξ : 0 ≤ ξ) :
    ENNReal.ofReal (Real.exp (ξ * a.rowScore ω p q)) ≤
      (l.map fun b => ENNReal.ofReal (Real.exp (ξ * (b.score ω p q + B)))).prod *
      (r.toList.map fun b => ENNReal.ofReal (Real.exp (ξ * b.score ω p q))).prod := by
  refine (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (h.score_le ω hB) hξ))).trans_eq ?_
  rw [mul_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le,
    ofReal_exp_mul_sum, ofReal_exp_mul_sum]

/-- The deterministic decomposition with all bounds, for any admissible start.
The choices work simultaneously for all weights and supporting prices. -/
theorem successive_crossings (hν : 0 ≤ ν) (hC : 2 * (1 + ν) ≤ C₀ * w) (hD : C₀ < D)
    (a : Path x y) (hx : 0 ≤ x.2) (hy : y.2 < 2*m)
    (hs : |(x.1 : ℝ) - ν * x.2 - γ| ≤ C₀ * w) :
    ∃ (ss : List Bool) (l : List Piece) (r : Option Piece),
      List.Forall₂ (fun b A => b ∈ A) l (crossingList m ν D w C₀ γ ss) ∧
      (∀ b ∈ r, b ∈ pieces (tube m ν (lastCenter D w γ ss) D w)) ∧
      (l ++ r.toList).Pairwise Piece.separate ∧
      (∀ t, a.Visits t → |(t.1 : ℝ) - ν * t.2 - γ| ≤ ((ss.length : ℝ) + 3) * D * w) ∧
      ∀ (ω : Site → ℝ) (p q B : ℝ), |p - q| ≤ B →
        a.rowScore ω p q ≤ (l.map fun b => b.score ω p q + B).sum +
          (r.toList.map fun b => b.score ω p q).sum := by
  obtain ⟨ss, l, r, h⟩ := exists_cuts hν hC hD a hx hy hs
  have hR : 0 ≤ D * w := (by positivity : (0 : ℝ) ≤ 2 * (1 + ν)).trans (crossing_radius hC hD)
  exact ⟨ss, l, r, h.family, h.remainder, h.pairwise, h.displacement hR,
    fun ω _ _ _ hB => h.score_le ω hB⟩

end LPP.Tube
