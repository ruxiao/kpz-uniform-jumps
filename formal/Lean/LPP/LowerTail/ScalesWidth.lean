module

public import LPP.LowerTail.Scales
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Width of endpoint sublevel intervals

Proved, pp. 36–39. The discrete convexity inequality gives a supporting
line at every integer displacement, so each sublevel set is an interval.
Appending horizontal steps to a minimizer gives the lower width bound.
The long-displacement cost bound gives the upper width bound.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace LPP.LowerTail
open Shape

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p p₀ C c V : ℝ} {m : ℤ} {i j k : ℕ}

/-- A discrete convex sequence lies above each forward-difference line. -/
private theorem support_difference {a : ℕ → ℝ}
    (hd : Monotone (fun i ↦ a (i + 1) - a i)) (j k : ℕ) :
    a j + (k - (j : ℝ)) * (a (j + 1) - a j) ≤ a k := by
  rcases le_total j k with h | h
  · induction k, h using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      rw [Nat.cast_succ]
      linarith only [ih, hd hk]
  · induction j, h using Nat.le_induction with
    | base => simp
    | succ j hj ih =>
      have hstep : a (j + 1) - a j ≤ a (j + 1 + 1) - a (j + 1) := hd (Nat.le_succ j)
      have hkj := (Nat.cast_le (α := ℝ)).mpr hj
      rw [Nat.cast_succ]
      linarith only [ih, hstep, mul_le_mul_of_nonpos_left hstep (sub_nonpos.mpr hkj)]

private theorem ncard_nat_Icc (i j : ℕ) : (Icc i j).ncard = j + 1 - i := by
  rw [← Finset.coe_Icc, ncard_coe_finset, Nat.card_Icc]

variable (hμ : ConditionB μ)
include hμ

theorem monotone_cost_difference (p : ℝ) (hm : 0 < m) :
    Monotone (fun j ↦ endpointCost μ p hm (j + 1) - endpointCost μ p hm j) := by
  refine monotone_nat_of_le_succ fun j ↦ ?_
  have h := cost_convex hμ p (price μ p) hm (Int.natCast_nonneg j)
  simp only [endpointCost, Nat.cast_add, Nat.cast_one]
  linarith only [h]

/-- The secant inequality, with both denominators cleared. -/
theorem endpointCost_secant (p : ℝ) (hm : 0 < m) (hij : i ≤ j) (hjk : j ≤ k) :
    (k - (i : ℝ)) * (endpointCost μ p hm j - endpointCost μ p hm i) ≤
      (j - (i : ℝ)) * (endpointCost μ p hm k - endpointCost μ p hm i) := by
  have h := support_difference (monotone_cost_difference hμ p hm) j
  have h₁ := mul_le_mul_of_nonneg_left (h i)
    (sub_nonneg.mpr ((Nat.cast_le (α := ℝ)).mpr hjk))
  have h₂ := mul_le_mul_of_nonneg_left (h k)
    (sub_nonneg.mpr ((Nat.cast_le (α := ℝ)).mpr hij))
  linarith only [h₁, h₂]

theorem costBand_ordConnected (p : ℝ) (hm : 0 < m) (V : ℝ) :
    OrdConnected (costBand μ p hm V) := by
  refine ⟨fun i hi k hk j hj ↦ ?_⟩
  change endpointCost μ p hm j ≤ 2 * V
  change endpointCost μ p hm i ≤ 2 * V at hi
  change endpointCost μ p hm k ≤ 2 * V at hk
  have h := support_difference (monotone_cost_difference hμ p hm) j
  rcases le_total 0 (endpointCost μ p hm (j + 1) - endpointCost μ p hm j) with hd | hd
  · have h₁ := sub_nonneg.mpr ((Nat.cast_le (α := ℝ)).mpr hj.2)
    exact (le_add_of_nonneg_right (mul_nonneg h₁ hd)).trans ((h k).trans hk)
  · have h₁ := sub_nonpos.mpr ((Nat.cast_le (α := ℝ)).mpr hj.1)
    exact (le_add_of_nonneg_right (mul_nonneg_of_nonpos_of_nonpos h₁ hd)).trans ((h i).trans hi)

theorem costBand_interval (hp : (∫ x, x ∂μ) < p) {hm : 0 < m} (hV : costScale μ p hm ≤ V) :
    ∃ a b : ℕ, a ≤ b ∧ costBand μ p hm V = Icc a b ∧ widthAt μ p hm V = b + 1 - a := by
  let S := costBand μ p hm V
  have hs : S.Nonempty := ⟨_, firstMin_mem hμ hp hV⟩
  have hb := (costBand_finite hμ hp hm V).bddAbove
  have ha := Nat.sInf_mem hs
  have hc := Nat.sSup_mem hs hb
  have he : S = Icc (sInf S) (sSup S) :=
    Subset.antisymm (fun _ h ↦ ⟨Nat.sInf_le h, le_csSup hb h⟩)
      ((costBand_ordConnected hμ p hm V).out ha hc)
  exact ⟨_, _, Nat.sInf_le hc, he, (congrArg Set.ncard he).trans (ncard_nat_Icc _ _)⟩

/-- The two displacements used to compare with stationary increments on p. 39. -/
theorem pair_in_costBand (hp : (∫ x, x ∂μ) < p) {hm : 0 < m} (hV : costScale μ p hm ≤ V)
    (hk : k < widthAt μ p hm V) :
    ∃ i : ℕ, i ∈ costBand μ p hm V ∧ i + k ∈ costBand μ p hm V := by
  obtain ⟨a, b, hab, he, hw⟩ := costBand_interval hμ hp hV
  rw [hw] at hk
  rw [he]
  exact ⟨a, ⟨le_rfl, hab⟩, ⟨by omega, by omega⟩⟩

theorem endpointCost_succ_le (p : ℝ) (hm : 0 < m) (j : ℕ) :
    endpointCost μ p hm (j + 1) ≤ endpointCost μ p hm j + p := by
  let q := price μ p
  have hi := integrable_endpoint hμ p q hm (Int.natCast_nonneg j)
  have hi' := integrable_endpoint hμ p q hm (Int.natCast_nonneg (j + 1))
  have h := integral_mono_ae hi (hi'.add (integrable_const p)) (by
    filter_upwards [hμ.ae_weights] with ω hω
    have h₁ : (0 : Site) ≤ ((j : ℤ), m - 1) := ⟨Int.natCast_nonneg j, by simp; omega⟩
    have e : Step ((j : ℤ), m - 1) ((j : ℤ) + 1, m - 1) := Or.inl rfl
    have hstep : ω ((j : ℤ), m - 1) ≤ passage ω e.le := by
      simpa using (Path.cons e (Path.nil _)).departure_le ω
    have hsum := (add_le_add le_rfl hstep).trans (passage_superadditive ω h₁ e.le)
    simp only [Pi.add_apply, endpointValue, rowValue, Int.cast_zero, Nat.cast_add,
      Nat.cast_one, Int.cast_add, Int.cast_natCast, Int.cast_one]
    linarith only [hsum, (hω ((j : ℤ) + 1, m - 1)).1])
  rw [integral_add' hi' (integrable_const p), integral_const, probReal_univ, one_smul] at h
  unfold endpointCost cost
  linarith only [h]

theorem endpointCost_right_le (p : ℝ) (hm : 0 < m) (j k : ℕ) :
    endpointCost μ p hm (j + k) ≤ endpointCost μ p hm j + p * k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, ← Nat.add_assoc]
    linarith only [ih, endpointCost_succ_le hμ p hm (j + k)]

theorem label_pos (hp : (∫ x, x ∂μ) < p) : 0 < p :=
  lt_of_le_of_lt ((realShape_mem hμ (z := (1, 0)) ⟨zero_le_one, le_rfl⟩).1.trans_eq
    (realShape_unit hμ)) hp

theorem widthAt_lower (hp : (∫ x, x ∂μ) < p) {hm : 0 < m} (hV : costScale μ p hm ≤ V) :
    ⌊V / p⌋₊ + 1 ≤ widthAt μ p hm V := by
  let a := firstMin μ p hm
  have hp' := label_pos hμ hp
  have hv := (costScale_pos hμ hp hm).le.trans hV
  have hsub : Icc a (a + ⌊V / p⌋₊) ⊆ costBand μ p hm V := by
    intro j hj
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj.1
    have hk : k ≤ ⌊V / p⌋₊ := Nat.le_of_add_le_add_left hj.2
    have hk' : (k : ℝ) * p ≤ V :=
      (le_div_iff₀ hp').mp ((Nat.cast_le.mpr hk).trans (Nat.floor_le (div_nonneg hv hp'.le)))
    have h := endpointCost_right_le hμ p hm (firstMin μ p hm) k
    rw [firstMin_spec hμ hp] at h
    change endpointCost μ p hm (firstMin μ p hm + k) ≤ 2 * V
    linarith only [h, hk', (minCost_le_scale hμ hp hm).trans hV]
  have h := ncard_le_ncard hsub (costBand_finite hμ hp hm V)
  rw [ncard_nat_Icc] at h
  unfold widthAt
  omega

theorem width_lower (hp : (∫ x, x ∂μ) < p) (hm : 0 < m) :
    costScale μ p hm / p < width μ p hm := by
  refine (Nat.lt_floor_add_one _).trans_le ?_
  exact_mod_cast widthAt_lower hμ hp (hm := hm) le_rfl

theorem FarBound.mem_width_le (h : FarBound μ p₀ C c) (hp : p₀ ≤ p) {hm : 0 < m}
    (hj : j ∈ costBand μ p hm (costScale μ p hm)) :
    (j : ℝ) ≤ max C (6 * price μ p₀ / (4 * c)) * m := by
  have h₀ := h.mem_costBand_le hμ hp hj
  rw [max_mul_of_nonneg _ _ (Int.cast_nonneg hm.le)]
  refine h₀.trans (max_le_max le_rfl ?_)
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (mul_pos (by norm_num) h.margin_pos).le
  linarith only [costScale_linear hμ h.label hp hm]

/-- The width and first minimizer have common linear upper bounds uniform
over all labels above `p₀`. -/
theorem scales_linear (hp₀ : (∫ x, x ∂μ) < p₀) :
    ∃ K : ℝ, 0 < K ∧ ∀ p ≥ p₀, ∀ {m : ℤ} (hm : 0 < m),
      (firstMin μ p hm : ℝ) ≤ K * m ∧ (width μ p hm : ℝ) ≤ K * m := by
  obtain ⟨C, c, h⟩ := exists_farBound hμ hp₀
  let D := max C (6 * price μ p₀ / (4 * c))
  have hD : 0 < D := h.cutoff_pos.trans_le (le_max_left _ _)
  refine ⟨D + 1, by positivity, ?_⟩
  intro p hp m hm
  have hm₁ : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hmem : ∀ j ∈ costBand μ p hm (costScale μ p hm), (j : ℝ) ≤ D * m :=
    fun _ hj ↦ h.mem_width_le hμ hp hj
  constructor
  · exact (hmem _ (firstMin_mem hμ (hp₀.trans_le hp) le_rfl)).trans (by linarith)
  have hsub : costBand μ p hm (costScale μ p hm) ⊆ Iic ⌊D * m⌋₊ :=
    fun _ hj ↦ Nat.le_floor (hmem _ hj)
  have hw := ncard_le_ncard hsub (finite_Iic _)
  rw [← Finset.coe_Iic, ncard_coe_finset, Nat.card_Iic] at hw
  refine (show (width μ p hm : ℝ) ≤ ((⌊D * m⌋₊ + 1 : ℕ) : ℝ) from Nat.cast_le.mpr hw).trans ?_
  rw [Nat.cast_succ]
  linarith only [hm₁, Nat.floor_le (mul_nonneg hD.le (Int.cast_nonneg hm.le))]

end LPP.LowerTail
