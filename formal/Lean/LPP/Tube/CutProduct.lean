module

public import LPP.Tube.CutWitness

/-!
# The expected product for a fixed sign sequence, p. 47

We enlarge the admissible paths to lists of arbitrary disjoint crossings and
one optional remainder, with centers prescribed by the sign sequence.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace LPP.Tube

/-- The supremum over arbitrary disjoint choices from the crossing families. -/
def cutProduct (m : ℤ) (ν D : ℝ) (w : ℕ) (C₀ γ p q ξ B : ℝ) (hξ : 0 ≤ ξ)
    (ss : List Bool) : (Site → ℝ) → ℝ≥0∞ :=
  FactorFamily.listPeak (cutFactors m ν D w C₀ γ p q ξ B hξ ss)

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {m : ℤ} {ν γ D C₀ : ℝ} {w : ℕ}
  {x y : Site} {a : Path x y} {ss : List Bool} {l : List Piece} {r : Option Piece}
  {p q B ξ : ℝ} {M : ℝ≥0∞}

theorem measurable_cutProduct (m : ℤ) (ν D : ℝ) (w : ℕ) (C₀ γ p q ξ B : ℝ)
    (hξ : 0 ≤ ξ) (ss : List Bool) :
    Measurable (cutProduct m ν D w C₀ γ p q ξ B hξ ss) :=
  FactorFamily.measurable_listPeak _

theorem Cuts.prod_le_cutProduct (h : Cuts m ν D w C₀ γ a ss l r) (ω : Site → ℝ)
    (p q ξ B : ℝ) (hξ : 0 ≤ ξ) :
    ((cutWitness p q ξ B hξ l r).map fun t => t.value ω).prod ≤
      cutProduct m ν D w C₀ γ p q ξ B hξ ss ω := by
  rw [cutProduct, FactorFamily.listPeak_eq]
  exact FactorFamily.prod_le_peak_bundle (h.admissible p q ξ B hξ) ω

theorem Cuts.le_cutProduct (h : Cuts m ν D w C₀ γ a ss l r) (ω : Site → ℝ)
    (hB : |p - q| ≤ B) (hξ : 0 ≤ ξ) :
    ENNReal.ofReal (Real.exp (ξ * a.rowScore ω p q)) ≤
      cutProduct m ν D w C₀ γ p q ξ B hξ ss ω :=
  (h.le_witness_prod ω hB hξ).trans (h.prod_le_cutProduct ω p q ξ B hξ)

private theorem cutFactors_prod_le (hξ : 0 ≤ ξ)
    (hc : ∀ γ σ : ℝ, |σ| = 1 →
      (pieceFactors (crossings m ν γ D w C₀ σ) p q ξ B hξ).mean μ ≤ 1/4)
    (hr : ∀ γ : ℝ, (pieceFactors (pieces (tube m ν γ D w)) p q ξ 0 hξ).optional.mean μ ≤ M)
    (γ : ℝ) (ss : List Bool) :
    ((cutFactors m ν D w C₀ γ p q ξ B hξ ss).map fun A => A.mean μ).prod ≤
      (1/4 : ℝ≥0∞) ^ ss.length * M := by
  induction ss generalizing γ with
  | nil => simpa [cutFactors, crossingList, lastCenter] using hr γ
  | cons s ss ih =>
    rw [List.length_cons, pow_succ', mul_assoc]
    exact mul_le_mul' (hc γ (sign s) (abs_sign s)) (ih (γ + sign s * D * w))

/-- One factor of a quarter per completed crossing. No independence between
the maxima is needed. -/
theorem cutProduct_mean_le (hξ : 0 ≤ ξ)
    (hc : ∀ γ σ : ℝ, |σ| = 1 →
      (pieceFactors (crossings m ν γ D w C₀ σ) p q ξ B hξ).mean μ ≤ 1/4)
    (hr : ∀ γ : ℝ, (pieceFactors (pieces (tube m ν γ D w)) p q ξ 0 hξ).optional.mean μ ≤ M)
    (γ : ℝ) (ss : List Bool) :
    (∫⁻ ω, cutProduct m ν D w C₀ γ p q ξ B hξ ss ω ∂iid μ) ≤
      (1/4 : ℝ≥0∞) ^ ss.length * M :=
  (FactorFamily.mean_list_le μ _).trans (cutFactors_prod_le hξ hc hr γ ss)

/-- In particular the same bound applies to the supremum of actual products
of the successive pieces of paths yielding this sign list. -/
theorem path_product_mean_le (hξ : 0 ≤ ξ)
    (hc : ∀ γ σ : ℝ, |σ| = 1 →
      (pieceFactors (crossings m ν γ D w C₀ σ) p q ξ B hξ).mean μ ≤ 1/4)
    (hr : ∀ γ : ℝ, (pieceFactors (pieces (tube m ν γ D w)) p q ξ 0 hξ).optional.mean μ ≤ M)
    (γ : ℝ) (ss : List Bool) :
    (∫⁻ ω, ⨆ t : {t : List Piece × Option Piece //
        ∃ b : Piece, Cuts m ν D w C₀ γ b.path ss t.1 t.2},
      (t.val.1.map fun b => ENNReal.ofReal (Real.exp (ξ * (b.score ω p q + B)))).prod *
        (t.val.2.toList.map fun b => ENNReal.ofReal (Real.exp (ξ * b.score ω p q))).prod ∂iid μ) ≤
      (1/4 : ℝ≥0∞) ^ ss.length * M := by
  refine le_trans ?_ (cutProduct_mean_le hξ hc hr γ ss)
  refine lintegral_mono fun ω => iSup_le fun t => ?_
  obtain ⟨b, ht⟩ := t.property
  rw [← cutWitness_prod ω p q ξ B hξ]
  exact ht.prod_le_cutProduct ω p q ξ B hξ

end LPP.Tube
