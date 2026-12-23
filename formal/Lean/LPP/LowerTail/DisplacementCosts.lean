module

public import LPP.LowerTail.Displacement
public import LPP.LowerTail.Short
import Mathlib.Tactic.Linarith

/-!
# Extending a choice of endpoint displacements to twice the height, p. 42

Heights of the LPP pieces are positive integers and displacements are
natural numbers. Initial displacements at heights up to m are extended
by concatenating with a piece of displacement j_m. Subadditivity gives
bounds for the extended costs and absolute first moments.
-/

@[expose] public section
noncomputable section
open MeasureTheory

namespace LPP.LowerTail
open Shape

variable {k : ℤ → ℕ} {m r : ℤ} {D H p : ℝ}
  {μ : Measure ℝ} [IsProbabilityMeasure μ]

def displacementTwice (k : ℤ → ℕ) (m r : ℤ) : ℕ :=
  if r ≤ m then k r else k m + k (r - m)

theorem displacementTwice_of_le (k : ℤ → ℕ) (hr : r ≤ m) :
    displacementTwice k m r = k r := ite_eq_left hr

theorem displacementTwice_of_lt (k : ℤ → ℕ) (hr : m < r) :
    displacementTwice k m r = k m + k (r - m) := ite_eq_right hr.not_ge

/-- It suffices to check the defect on pairs of positive heights. -/
theorem displacementTwice_bound (hm : 0 < m) (h₀ : k 0 = 0) (hD : 0 ≤ D)
    (hd : ∀ i j : ℤ, 0 < i → 0 < j → i + j ≤ m →
      |(k (i + j) : ℝ) - k i - k j| ≤ D) (hr : 0 ≤ r) (hrm : r ≤ 2 * m) :
    |(displacementTwice k m r : ℝ) - (k m : ℝ) / m * r| ≤ 2 * D := by
  let f := fun i : ℕ ↦ (k i : ℝ)
  have hf (i j : ℕ) (h : i + j ≤ m.toNat) : |f (i + j) - f i - f j| ≤ D := by
    rcases i.eq_zero_or_pos with rfl | hi
    · simp [f, h₀, hD]
    rcases j.eq_zero_or_pos with rfl | hj
    · simp [f, h₀, hD]
    simp only [f, Nat.cast_add]
    exact hd _ _ (by omega) (by omega) (by omega)
  have he : extendDisplacement f m.toNat r.toNat = (displacementTwice k m r : ℝ) := by
    rcases le_or_gt r m with h | h
    · rw [extendDisplacement_of_le _ (show r.toNat ≤ m.toNat by omega),
        displacementTwice_of_le _ h]
      simp only [f, Int.toNat_of_nonneg hr]
    · rw [extendDisplacement_of_lt _ (show m.toNat < r.toNat by omega),
        displacementTwice_of_lt _ h]
      simp only [f, Int.toNat_of_nonneg hm.le, Nat.cast_add,
        show ((r.toNat - m.toNat : ℕ) : ℤ) = r - m by omega]
  have hs := displacement_stability_twice (show 0 < m.toNat by omega)
    (show f 0 = 0 by simp [f, h₀]) hf (show r.toNat ≤ 2 * m.toNat by omega)
  rw [he] at hs
  have hm' : (m.toNat : ℝ) = m := by exact_mod_cast Int.toNat_of_nonneg hm.le
  have hr' : (r.toNat : ℝ) = r := by exact_mod_cast Int.toNat_of_nonneg hr
  simpa only [f, Int.toNat_of_nonneg hm.le, hm', hr'] using hs

variable (hμ : ConditionB μ) (hp : (∫ x, x ∂μ) < p)

include hμ hp

theorem costScale_le_of_displacement_cost (hm : 0 < m)
    (hk : ∀ {i : ℤ} (hi : 0 < i), i ≤ m → endpointCost μ p hi (k i) ≤ H)
    (hr : 0 < r) (hrm : r ≤ m) :
    costScale μ p hr ≤ H + 2 * costScale μ p hm :=
  add_le_add ((minCost_le hμ hp hr (k r)).trans (hk hr hrm))
    (freeAbsMean_le_twice_scale hμ hp hr hm hrm)

/-- Beyond m the first part always goes to the minimizing endpoint.
This costs at most one additional cost scale. -/
theorem displacementTwice_cost (hm : 0 < m) (hkm : k m = firstMin μ p hm)
    (hk : ∀ {i : ℤ} (hi : 0 < i), i ≤ m → endpointCost μ p hi (k i) ≤ H)
    (hr : 0 < r) (hrm : r ≤ 2 * m) :
    endpointCost μ p hr (displacementTwice k m r) ≤ H + costScale μ p hm := by
  rcases le_or_gt r m with h | h
  · rw [displacementTwice_of_le _ h]
    exact (hk hr h).trans (le_add_of_nonneg_right (costScale_pos hμ hp hm).le)
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℤ, 0 < s ∧ r = m + s := ⟨r - m, sub_pos.mpr h, by omega⟩
  rw [displacementTwice_of_lt _ h, add_sub_cancel_left, hkm, add_comm H]
  refine (endpointCost_add hμ p hm hs _ _).trans (add_le_add ?_ (hk hs (by omega)))
  rw [firstMin_spec hμ hp]
  exact minCost_le_scale hμ hp hm

theorem displacementTwice_absMean (hm : 0 < m) (hkm : k m = firstMin μ p hm)
    (hk : ∀ {i : ℤ} (hi : 0 < i), i ≤ m → endpointCost μ p hi (k i) ≤ H)
    (hr : 0 < r) (hrm : r ≤ 2 * m) :
    absMean (iid μ) (fun ω ↦ endpointValue ω p (price μ p) hr
      (Int.natCast_nonneg (displacementTwice k m r))) ≤ H + 13 * costScale μ p hm := by
  have hd : freeAbsMean μ p hr ≤ 6 * costScale μ p hm := by
    rcases le_or_gt r m with h | h
    · linarith only [freeAbsMean_le_twice_scale hμ hp hr hm h, costScale_pos hμ hp hm]
    obtain ⟨s, hs, rfl⟩ : ∃ s : ℤ, 0 < s ∧ r = m + s := ⟨r - m, sub_pos.mpr h, by omega⟩
    linarith only [freeAbsMean_add hμ hp hm hs, freeAbsMean_le_scale hμ hp hm,
      freeAbsMean_le_twice_scale hμ hp hs hm (by omega)]
  refine (endpoint_absMean_le hμ hp hr _).trans ?_
  linarith only [hd, displacementTwice_cost hμ hp hm hkm hk hr hrm]

end LPP.LowerTail

