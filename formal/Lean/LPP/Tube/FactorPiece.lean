module

public import LPP.Tube.FactorBasic
public import LPP.Tube.Basic

/-!
# Exponential factors for pieces, pp. 46–47

The shift pays for a separating step. For the final remainder use zero
shift and adjoin the empty witness of value one.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace LPP.Tube

def Piece.factor (a : Piece) (p q ξ B : ℝ) (hξ : 0 ≤ ξ) : Factor where
  sites := insert a.finish a.path.departureSites
  value := fun ω => ENNReal.ofReal (Real.exp (ξ * (a.score ω p q + B)))
  measurable := by
    have hm : Measurable fun ω => a.score ω p q :=
      ((a.path.measurable_departure.add (measurable_pi_apply _)).sub measurable_const).sub
        measurable_const
    exact ((measurable_const.mul (hm.add measurable_const)).exp).ennreal_ofReal
  mono := by
    intro ω η h
    have hd : a.path.departure ω ≤ a.path.departure η := by
      rw [a.path.departure_eq_sum_sites, a.path.departure_eq_sum_sites]
      exact Finset.sum_le_sum fun v _ => h v
    have hs : a.score ω p q ≤ a.score η p q :=
      sub_le_sub (sub_le_sub (add_le_add hd (h a.finish)) le_rfl) le_rfl
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (add_le_add_left hs _) hξ))
  congr := by
    intro ω η h
    have hd : a.path.departure ω = a.path.departure η := by
      rw [a.path.departure_eq_sum_sites, a.path.departure_eq_sum_sites]
      exact Finset.sum_congr rfl fun v hv => h v (Finset.mem_insert_of_mem hv)
    simp only [score, Path.rowScore, hd, h a.finish (Finset.mem_insert_self ..)]

theorem Piece.disjoint_factor_iff (a b : Piece) (p q ξ B C : ℝ) (hξ : 0 ≤ ξ) :
    Disjoint (a.factor p q ξ B hξ).sites (b.factor p q ξ C hξ).sites ↔ a.separate b :=
  ((a.test p q B).separate_iff (b.test p q C)).symm

def pieceFactors (A : Set Piece) (p q ξ B : ℝ) (hξ : 0 ≤ ξ) : FactorFamily :=
  FactorFamily.ofIndexed (fun a : A => a.val.factor p q ξ B hξ)

theorem peak_pieceFactors (A : Set Piece) (p q ξ B : ℝ) (hξ : 0 ≤ ξ) (ω : Site → ℝ) :
    (pieceFactors A p q ξ B hξ).peak ω =
      ⨆ a : A, ENNReal.ofReal (Real.exp (ξ * (a.val.score ω p q + B))) := by
  apply le_antisymm
  · refine FactorFamily.peak_le ?_
    rintro _ ⟨a,rfl⟩
    exact le_iSup (fun b : A => ENNReal.ofReal (Real.exp (ξ * (b.val.score ω p q + B)))) a
  · exact iSup_le fun a => FactorFamily.value_le_peak
      (A := pieceFactors A p q ξ B hξ) (a := a.val.factor p q ξ B hξ) ⟨a,rfl⟩ ω

theorem FactorFamily.mean_optional_le (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (A : FactorFamily) : A.optional.mean μ ≤ 1 + A.mean μ := by
  have h : (∫⁻ _ : Site → ℝ, (1 : ℝ≥0∞) ∂iid μ) = 1 := by simp
  unfold mean
  rw [← h, ← lintegral_add_left measurable_const]
  refine lintegral_mono fun ω => ?_
  rw [peak_optional]
  exact max_le le_self_add le_add_self

end LPP.Tube
