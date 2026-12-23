module

public import LPP.Tube.Cut
public import LPP.Tube.FactorList
public import LPP.Tube.FactorPiece

/-!
# Certificates for the product of successive crossings, p. 47

A deterministic sign list prescribes a list of factor families. The last
factor is mandatory in the list, but it accepts an empty witness. The cut
of each individual path is admissible for this enlarged list.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace LPP.Tube

/-- Deterministic families for a fixed list of signs. -/
def cutFactors (m : ℤ) (ν D : ℝ) (w : ℕ) (C₀ γ p q ξ B : ℝ) (hξ : 0 ≤ ξ)
    (ss : List Bool) : List FactorFamily :=
  ((crossingList m ν D w C₀ γ ss).map fun A => pieceFactors A p q ξ B hξ) ++
    [(pieceFactors (pieces (tube m ν (lastCenter D w γ ss) D w)) p q ξ 0 hξ).optional]

/-- The empty remainder has value one and uses no vertex. -/
def remainderFactor (p q ξ : ℝ) (hξ : 0 ≤ ξ) : Option Piece → Factor
  | none => Factor.unit
  | some b => b.factor p q ξ 0 hξ

def cutWitness (p q ξ B : ℝ) (hξ : 0 ≤ ξ) (l : List Piece) (r : Option Piece) : List Factor :=
  (l.map fun b => b.factor p q ξ B hξ) ++ [remainderFactor p q ξ hξ r]

variable {m : ℤ} {ν γ D C₀ : ℝ} {w : ℕ} {x y : Site}
  {a : Path x y} {ss : List Bool} {l : List Piece} {r : Option Piece} {p q B ξ : ℝ}

private theorem witness_forall₂ {As : List (Set Piece)} {E : Set Piece}
    (hl : List.Forall₂ (fun b A => b ∈ A) l As) (hr : ∀ b ∈ r, b ∈ E)
    (p q ξ B : ℝ) (hξ : 0 ≤ ξ) :
    List.Forall₂ (fun t A => t ∈ A.factors) (cutWitness p q ξ B hξ l r)
      ((As.map fun A => pieceFactors A p q ξ B hξ) ++ [(pieceFactors E p q ξ 0 hξ).optional]) := by
  induction hl with
  | nil =>
    cases r with
    | none => exact .cons (Or.inl rfl) .nil
    | some b => exact .cons (Or.inr ⟨⟨b, hr b rfl⟩, rfl⟩) .nil
  | @cons b A _ _ hb _ ih => exact .cons ⟨⟨b, hb⟩, rfl⟩ ih

private theorem witness_pairwise (hd : (l ++ r.toList).Pairwise Piece.separate)
    (p q ξ B : ℝ) (hξ : 0 ≤ ξ) :
    (cutWitness p q ξ B hξ l r).Pairwise (fun a b => Disjoint a.sites b.sites) := by
  obtain ⟨hl, _, hr⟩ := List.pairwise_append.mp hd
  refine List.pairwise_append.mpr ⟨?_, by simp, ?_⟩
  · rw [List.pairwise_map]
    exact hl.imp fun {a b} hab => (a.disjoint_factor_iff b p q ξ B B hξ).mpr hab
  · intro t ht u hu
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ht
    obtain rfl := List.mem_singleton.mp hu
    cases r with
    | none => simp [remainderFactor, Factor.unit]
    | some b =>
      exact (a.disjoint_factor_iff b p q ξ B 0 hξ).mpr (hr a ha b (by simp))

theorem Cuts.admissible (h : Cuts m ν D w C₀ γ a ss l r) (p q ξ B : ℝ) (hξ : 0 ≤ ξ) :
    FactorFamily.Admissible (cutFactors m ν D w C₀ γ p q ξ B hξ ss)
      (cutWitness p q ξ B hξ l r) :=
  ⟨witness_forall₂ h.family h.remainder p q ξ B hξ,
    witness_pairwise h.pairwise p q ξ B hξ⟩

theorem cutWitness_prod (ω : Site → ℝ) (p q ξ B : ℝ) (hξ : 0 ≤ ξ)
    (l : List Piece) (r : Option Piece) :
    ((cutWitness p q ξ B hξ l r).map fun a => a.value ω).prod =
      (l.map fun b => ENNReal.ofReal (Real.exp (ξ * (b.score ω p q + B)))).prod *
      (r.toList.map fun b => ENNReal.ofReal (Real.exp (ξ * b.score ω p q))).prod := by
  cases r <;> simp [cutWitness, List.prod_append, Function.comp_def, remainderFactor,
    Piece.factor, Factor.unit]

theorem Cuts.le_witness_prod (h : Cuts m ν D w C₀ γ a ss l r) (ω : Site → ℝ)
    (hB : |p - q| ≤ B) (hξ : 0 ≤ ξ) :
    ENNReal.ofReal (Real.exp (ξ * a.rowScore ω p q)) ≤
      ((cutWitness p q ξ B hξ l r).map fun t => t.value ω).prod := by
  rw [cutWitness_prod]
  exact h.ofReal_exp_le ω hB hξ

end LPP.Tube
