module

public import LPP.LowerTail.DoubleSplit
public import LPP.LowerTail.Escape
public import LPP.LowerTail.ScalesAdd
import Mathlib.Tactic.Linarith

/-!
# Doubling the height of a cost band

Proved, Proposition 3.3, (3.11), pp. 38–40. For a fixed endpoint of
small cost, there is a positive probability that its score is high and
neither half has an exceptional displacement or score. A union bound
suffices, since both the original and rotated weights have the product
law. The resulting displacement bound is deterministic.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace LPP.LowerTail
open Shape

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p V V' H : ℝ} {m : ℤ} {j : ℕ}

/-- Exceptional weights for one of the two pieces. -/
private def exceptional (μ : Measure ℝ) [IsProbabilityMeasure μ] (p : ℝ)
    (hm : 0 < m) (V H : ℝ) : Set (Site → ℝ) :=
  reachesScore p (price μ p) hm univ (8 * V) ∪
  reachesScore p (price μ p) hm
    {j | 4000000 * H * widthAt μ p hm V ≤ |(j : ℝ) - firstMin μ p hm|} (-(24 * H * V))

private theorem exceptional_measurable (hm : 0 < m) :
    MeasurableSet (exceptional μ p hm V H) :=
  (measurableSet_reachesScore _ _ _ _ _).union (measurableSet_reachesScore _ _ _ _ _)

private theorem escape_numerical (hH : 1 ≤ H) :
    192 * (24 * H / (4000000 * H) + 1 / √(4000000 * H)) ≤ 1 / 8 := by
  have h : 0 < H := zero_lt_one.trans_le hH
  have hx : 2000 ≤ √(4000000 * H) :=
    (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith only [hH])
  have hy : 24 * H / (4000000 * H) ≤ 24 / 4000000 :=
    (div_le_iff₀ (by positivity)).mpr (by linarith)
  linarith only [hy, one_div_le_one_div_of_le (by norm_num) hx]

variable (hμ : ConditionB μ) (hp : (∫ x, x ∂μ) < p)
include hμ hp

theorem band_endpoint_good {hm : 0 < m} (hV : costScale μ p hm ≤ V)
    (hj : j ∈ costBand μ p hm V) :
    3 / 4 ≤ (iid μ).real {ω | -(16 * V) ≤
      endpointValue ω p (price μ p) hm (Int.natCast_nonneg j)} := by
  let X (ω : Site → ℝ) := endpointValue ω p (price μ p) hm (Int.natCast_nonneg j)
  let A := {ω | -(16 * V) ≤ X ω}
  have hmX : Measurable X :=
    measurable_rowValue_of_rows (W := id) p (price μ p) _ (fun v _ _ ↦ measurable_pi_apply v)
  have hA : MeasurableSet A := measurableSet_le measurable_const hmX
  have hv := (costScale_pos hμ hp hm).trans_le hV
  have hi : Integrable (fun ω ↦ (X ω)⁻) (iid μ) :=
    (integrable_endpoint hμ p (price μ p) hm (Int.natCast_nonneg j)).neg.sup (integrable_const _)
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun _ ↦ negPart_nonneg _) hi (16 * V)
  have hb := endpoint_loss_le hμ hp hm j
  have hbad : (iid μ).real Aᶜ ≤ 1 / 4 := by
    refine (measureReal_mono (μ := iid μ) (s₂ := {ω | 16 * V ≤ (X ω)⁻}) ?_).trans ?_
    · intro ω h
      have ht : X ω < -(16 * V) := lt_of_not_ge h
      exact (show 16 * V ≤ -X ω by linarith).trans le_sup_left
    · apply le_of_mul_le_mul_left _ (show 0 < 16 * V by positivity)
      refine hmarkov.trans (hb.trans ?_)
      change endpointCost μ p hm j ≤ 2 * V at hj
      linarith only [hj, hv, (freeAbsMean_le_scale hμ hp hm).trans hV]
  rw [probReal_compl_eq_one_sub hA] at hbad
  change 3 / 4 ≤ (iid μ).real A
  linarith only [hbad]

private theorem exceptional_bound {hm : 0 < m} (hV : costScale μ p hm ≤ V) (hH : 1 ≤ H) :
    (iid μ).real (exceptional μ p hm V H) ≤ 1 / 4 := by
  let U := freeScore p (price μ p) hm
  obtain ⟨he, hi, -⟩ := freeScore_spec hμ hp hm
  have hv := (costScale_pos hμ hp hm).trans_le hV
  have hu : (iid μ).real (reachesScore p (price μ p) hm univ (8 * V)) ≤ 1 / 8 := by
    refine le_trans (b := (iid μ).real {ω | 8 * V ≤ |U ω|}) ?_ ?_
    · apply ENNReal.toReal_mono (measure_ne_top _ _)
      apply measure_mono_ae
      filter_upwards [he] with ω hω
      rintro ⟨j, -, hj⟩
      exact (hj.trans ((free_le_iff hω _).mp le_rfl j)).trans (le_abs_self _)
    · apply le_of_mul_le_mul_left _ (show 0 < 8 * V by positivity)
      have hmarkov := mul_meas_ge_le_integral_of_nonneg
        (ae_of_all _ fun _ ↦ abs_nonneg _) hi.abs (8 * V)
      exact hmarkov.trans ((freeAbsMean_le_scale hμ hp hm).trans (hV.trans_eq (by ring)))
  have ht := (escape_bound hμ hp hV (L := 4000000 * H) (z := 24 * H)
    (by linarith only [hH]) (by linarith only [hH])).trans (escape_numerical hH)
  exact (measureReal_union_le _ _).trans ((add_le_add hu ht).trans_eq (by norm_num))

/-- Every displacement in the doubled slab's band is near twice the
original minimizing displacement. -/
theorem costBand_double_displacement {hm : 0 < m} (hV : costScale μ p hm ≤ V)
    (hV' : costScale μ p (add_pos hm hm) ≤ V') (hH : 1 ≤ H) (h : V' ≤ H * V)
    (hj : j ∈ costBand μ p (add_pos hm hm) V') :
    |(j : ℝ) - 2 * firstMin μ p hm| ≤ 8000000 * H * widthAt μ p hm V := by
  let q := price μ p
  let A := {ω | -(16 * V') ≤ endpointValue ω p q (add_pos hm hm) (Int.natCast_nonneg j)}
  let D := exceptional μ p hm V H
  let t : Site := (j, m + m - 1)
  have hD : (iid μ).real D ≤ 1 / 4 := exceptional_bound hμ hp hV hH
  have hD' : (iid μ).real (halfTurn t ⁻¹' D) ≤ 1 / 4 := by
    have hmD : MeasurableSet D := exceptional_measurable hm
    rw [(iid_halfTurn μ t).measureReal_preimage hmD.nullMeasurableSet]
    exact hD
  obtain ⟨ω, hω, hgood⟩ : ∃ ω ∈ A, ω ∉ D ∪ halfTurn t ⁻¹' D := by
    by_contra! hbad
    have ha : 3 / 4 ≤ (iid μ).real A := band_endpoint_good hμ hp hV' hj
    have he := ha.trans ((measureReal_mono (μ := iid μ)
      (show A ⊆ D ∪ halfTurn t ⁻¹' D from fun _ hω ↦ hbad _ hω)).trans
      ((measureReal_union_le _ _).trans (add_le_add hD hD')))
    norm_num at he
  obtain ⟨h₁, h₂⟩ := not_or.mp hgood
  obtain ⟨i, k, hik, hen⟩ := endpoint_split ω p q hm hm j
  let X (ω : Site → ℝ) (r : ℕ) := endpointValue ω p q hm (Int.natCast_nonneg r)
  have hsum : -(16 * V') ≤ X ω i + X (halfTurn t ω) k := le_trans hω hen
  have hu {ω : Site → ℝ} (hω : ω ∉ D) (r : ℕ) : X ω r < 8 * V :=
    lt_of_not_ge fun h' ↦ hω (Or.inl ⟨r, mem_univ _, h'⟩)
  have hd {ω : Site → ℝ} (hω : ω ∉ D) (r : ℕ) (hr : -(24 * H * V) ≤ X ω r) :
      |(r : ℝ) - firstMin μ p hm| < 4000000 * H * widthAt μ p hm V :=
    lt_of_not_ge fun h' ↦ hω (Or.inr ⟨r, h', hr⟩)
  change halfTurn t ω ∉ D at h₂
  have hv := (costScale_pos hμ hp hm).trans_le hV
  have hv' : V ≤ H * V := le_mul_of_one_le_left hv.le hH
  have hi := hd h₁ i (by linarith only [hsum, h, hv', hu h₂ k])
  have hk := hd h₂ k (by linarith only [hsum, h, hv', hu h₁ i])
  rw [← hik, Nat.cast_add]
  rw [abs_lt] at hi hk
  rw [abs_le]
  constructor <;> linarith only [hi.1, hi.2, hk.1, hk.2]

/-- Proposition 3.3, inequality (3.11) with a universal numerical constant. -/
theorem widthAt_double {hm : 0 < m} (hV : costScale μ p hm ≤ V)
    (hV' : costScale μ p (add_pos hm hm) ≤ V') (hH : 1 ≤ H) (h : V' ≤ H * V) :
    (widthAt μ p (add_pos hm hm) V' : ℝ) ≤ 16000001 * H * widthAt μ p hm V := by
  obtain ⟨a, b, hab, he, hw⟩ := costBand_interval hμ hp hV'
  have ha : a ∈ costBand μ p (add_pos hm hm) V' := he.symm ▸ left_mem_Icc.mpr hab
  have hb : b ∈ costBand μ p (add_pos hm hm) V' := he.symm ▸ right_mem_Icc.mpr hab
  have hl := (abs_le.mp (costBand_double_displacement hμ hp hV hV' hH h ha)).1
  have hu := (abs_le.mp (costBand_double_displacement hμ hp hV hV' hH h hb)).2
  have hw₁ : 1 ≤ (widthAt μ p hm V : ℝ) := by
    exact_mod_cast (show 1 ≤ widthAt μ p hm V from widthAt_pos hμ hp hV)
  have hw₂ : 1 ≤ H * widthAt μ p hm V := one_le_mul_of_one_le_of_one_le hH hw₁
  rw [hw, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
  linarith only [hl, hu, hw₂]

theorem costScale_double (hm : 0 < m) :
    costScale μ p (add_pos hm hm) ≤ 4 * costScale μ p hm := by
  unfold costScale
  linarith only [minCost_add hμ hp hm hm, minCost_nonneg hμ hp hm,
    freeAbsMean_add hμ hp hm hm]

theorem firstMin_double (hm : 0 < m) :
    |(firstMin μ p (add_pos hm hm) : ℝ) - 2 * firstMin μ p hm| ≤
      32000000 * width μ p hm := by
  have he := costBand_double_displacement hμ hp le_rfl le_rfl
    (by norm_num : (1 : ℝ) ≤ 4) (costScale_double hμ hp hm) (firstMin_mem hμ hp le_rfl)
  norm_num at he
  exact he

theorem width_double (hm : 0 < m) :
    (width μ p (add_pos hm hm) : ℝ) ≤ 64000004 * width μ p hm := by
  have he := widthAt_double hμ hp le_rfl le_rfl
    (by norm_num : (1 : ℝ) ≤ 4) (costScale_double hμ hp hm)
  norm_num at he
  exact he

end LPP.LowerTail
