module

public import LPP.LowerTail.FreeScore
public import LPP.LowerTail.Uniqueness
import Mathlib.Tactic.Linarith

/-!
# The unique optimal piece for a free terminal, p. 36

Proved. At a fixed price above the mean weight, the maximum over a row
is attained by a unique piece. The event covers all starting sites and
all positive integer heights.
-/

@[expose] public section

open MeasureTheory

namespace LPP.LowerTail

open Shape

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p q : ℝ} {m : ℤ}

/-- Proved. Translate the prescribed starting site to the origin. -/
theorem rowValue_translate (ω : Site → ℝ) (p q : ℝ) (hm : 0 < m)
    {x y : Site} (h : x ≤ y) (hy : y.2 = x.2 + m - 1) :
    rowValue ω p q h = endpointValue (translate x ω) p q hm (sub_nonneg.mpr h.1) := by
  rcases x with ⟨a,b⟩
  rcases y with ⟨c,d⟩
  change d = b + m - 1 at hy
  subst d
  simp [endpointValue, rowValue, passage_translate, translate, Prod.mk_add_mk,
    show m - 1 + b = b + m - 1 by ring]

private theorem free_piece_from (hμ : ConditionB μ) (hp : (∫ t, t ∂μ) < p)
    (x : Site) (hm : 0 < m) :
    ∀ᵐ ω ∂iid μ,
      (∀ (y : Site) (a : Path x y), y.2 = x.2 + m - 1 →
        a.rowScore ω p (price μ p) ≤ freeScore p (price μ p) hm (translate x ω)) ∧
      (∃ y : Site, ∃ a : Path x y, y.2 = x.2 + m - 1 ∧
        a.rowScore ω p (price μ p) = freeScore p (price μ p) hm (translate x ω)) := by
  have ht := (iid_translate μ x).quasiMeasurePreserving
  filter_upwards [ht.ae (freeScore_spec hμ hp hm).1, ht.ae (freeScore_attained hμ hp hm)]
    with ω he ha
  constructor
  · intro y a hy
    apply le_trans (a.rowScore_le _ _ _)
    rw [rowValue_translate ω _ _ hm a.le hy]
    have hbound := (free_le_iff he _).mp le_rfl (y.1 - x.1).toNat
    simpa only [Int.toNat_of_nonneg (sub_nonneg.mpr a.le.1)] using hbound
  · obtain ⟨j,hj⟩ := ha
    let y : Site := (x.1 + j, x.2 + m - 1)
    have h : x ≤ y := ⟨by dsimp [y]; omega, by dsimp [y]; omega⟩
    obtain ⟨a,ha⟩ := exists_optimal_piece ω p (price μ p) h
    refine ⟨y,a,rfl,?_⟩
    rw [ha, rowValue_translate ω _ _ hm h rfl, hj]
    simp [y]

/-- Proved. The free value translated to every lattice start dominates all
admissible scores and is attained by a unique pair of terminal and path. -/
theorem ae_unique_free_piece (hμ : ConditionB μ) (hp : (∫ t, t ∂μ) < p) :
    ∀ᵐ ω ∂iid μ, ∀ (x : Site) (m : ℤ) (hm : 0 < m),
      (∀ (y : Site) (a : Path x y), y.2 = x.2 + m - 1 →
        a.rowScore ω p (price μ p) ≤ freeScore p (price μ p) hm (translate x ω)) ∧
      (∃! a : Σ y, Path x y, a.1.2 = x.2 + m - 1 ∧
        a.2.rowScore ω p (price μ p) = freeScore p (price μ p) hm (translate x ω)) := by
  refine ae_all_iff.mpr fun x => ae_all_iff.mpr fun m => ae_all_iff.mpr fun hm => ?_
  filter_upwards [free_piece_from hμ hp x hm, ae_rowScore_injective hμ p (price μ p)]
    with ω hω hi
  obtain ⟨hle,y,a,hy,ha⟩ := hω
  refine ⟨hle, ⟨y,a⟩, ⟨hy,ha⟩, ?_⟩
  rintro ⟨z,b⟩ ⟨_,hb⟩
  exact hi x z y b a (hb.trans ha.symm)

end LPP.LowerTail
