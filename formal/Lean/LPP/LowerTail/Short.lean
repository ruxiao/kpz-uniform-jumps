module

public import LPP.LowerTail.DoubleSplit
public import LPP.LowerTail.ScalesRegular
public import LPP.LowerTail.ScalesAdd
import Mathlib.Tactic.Linarith

/-!
# Connections of shorter duration, p. 41

Split at the first entrance into the upper slab. Keeping the lower slab
fixed, the rotated upper free maximum has nonpositive mean. Hence the
mean loss of any prescribed full connection dominates that of the free
lower piece. This proves the short-duration estimate directly by averaging.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace LPP.LowerTail
open Shape

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : ℝ} {m r l : ℤ}

theorem endpointValue_congr_rows {ω η : Site → ℝ} (p q : ℝ) (hm : 0 < m) {i j : ℤ} (h : i ≤ j)
    (he : ∀ v : Site, 0 ≤ v.2 → v.2 < m → ω v = η v) :
    endpointValue ω p q hm h = endpointValue η p q hm h := by
  have hu : (i, (0 : ℤ)) ≤ (j, m - 1) := ⟨h, by dsimp; omega⟩
  have hp : passage ω hu = passage η hu := by
    have hrow (v : Site) (h₁ : (i, (0 : ℤ)) ≤ v) (h₂ : v < (j, m - 1)) : ω v = η v :=
      he v h₁.2 (by have := h₂.le.2; dsimp at this; omega)
    exact le_antisymm (passage_mono_on hu fun v hl hh => (hrow v hl hh).le)
      (passage_mono_on hu fun v hl hh => (hrow v hl hh).ge)
  unfold endpointValue rowValue
  rw [hp, he (j, m - 1) hu.2 (by dsimp; omega)]

theorem endpoint_split_joinRows (ω η : Site → ℝ) (p q : ℝ)
    (hr : 0 < r) (hl : 0 < l) (j : ℕ) :
    ∃ i k : ℕ, i + k = j ∧
      endpointValue (joinRows r (ω, η)) p q (add_pos hr hl) (Int.natCast_nonneg j) ≤
        endpointValue ω p q hr (Int.natCast_nonneg i) +
        endpointValue (halfTurn (j, r + l - 1) η) p q hl (Int.natCast_nonneg k) := by
  obtain ⟨i, k, he, hs⟩ := endpoint_split (joinRows r (ω, η)) p q hr hl j
  refine ⟨i, k, he, hs.trans_eq (congrArg₂ (· + ·) ?_ ?_)⟩
  · exact endpointValue_congr_rows p q hr _ fun _ _ hv => ite_eq_left hv
  · apply endpointValue_congr_rows
    intro v _ hv
    unfold halfTurn joinRows
    exact ite_eq_right (by simp only [Prod.snd_sub]; omega)

variable (hμ : ConditionB μ) (hp : (∫ x, x ∂μ) < p)
include hμ hp

/-- Averaging over the independent upper slab cannot reduce the loss below
the negative part of the free maximum on the lower slab. -/
theorem freeLoss_le_endpoint_loss (hr : 0 < r) (hl : 0 < l) (j : ℕ) :
    freeLoss μ p hr ≤
      ∫ ω, (endpointValue ω p (price μ p) (add_pos hr hl) (Int.natCast_nonneg j))⁻ ∂iid μ := by
  let q := price μ p
  let t : Site := (j, r + l - 1)
  let Y (η : Site → ℝ) := freeScore p q hl (halfTurn t η)
  let Z (ω : Site → ℝ) := (endpointValue ω p q (add_pos hr hl) (Int.natCast_nonneg j))⁻
  let F (z : (Site → ℝ) × (Site → ℝ)) := Z (joinRows r z)
  have hZ : Measurable Z := (measurable_rowValue_of_rows (W := id) p q _
    (fun v _ _ => measurable_pi_apply v)).neg.sup_const 0
  have hiZ : Integrable Z (iid μ) :=
    (integrable_endpoint hμ p q (add_pos hr hl) (Int.natCast_nonneg j)).neg.sup (integrable_const _)
  have hj := joinRows_preserving μ r
  have hi : Integrable F ((iid μ).prod (iid μ)) :=
    (hj.integrable_comp hZ.aestronglyMeasurable).mpr hiZ
  have he : (∫ ω, Z ω ∂iid μ) = ∫ ω, ∫ η, F (ω, η) ∂iid μ ∂iid μ := by
    rw [← integral_prod F hi]
    have he := integral_map_of_stronglyMeasurable hj.measurable
      (μ := (iid μ).prod (iid μ)) hZ.stronglyMeasurable
    rw [hj.map_eq] at he
    exact he
  obtain ⟨hu, hiu, hmean, -⟩ := freeScore_spec hμ hp hl
  have ht := iid_halfTurn μ t
  have hiY : Integrable Y (iid μ) := (ht.integrable_comp hiu.aestronglyMeasurable).mpr hiu
  have hY : (∫ η, Y η ∂iid μ) ≤ 0 := by
    have hy := integral_map_of_stronglyMeasurable ht.measurable
      (μ := iid μ) (measurable_freeScore p q hl).stronglyMeasurable
    rw [ht.map_eq] at hy
    exact hy.ge.trans hmean
  refine le_trans ?_ he.ge
  refine integral_mono_ae (integrable_loss hμ hp hr) hi.integral_prod_left ?_
  filter_upwards [hi.prod_right_ae, (freeScore_spec hμ hp hr).1] with ω hiω hω
  let X := freeScore p q hr ω
  change X⁻ ≤ ∫ η, F (ω, η) ∂iid μ
  refine sup_le ?_ (integral_nonneg fun _ => negPart_nonneg _)
  calc
    -X ≤ -X - ∫ η, Y η ∂iid μ := by linarith only [hY]
    _ = ∫ η, -X - Y η ∂iid μ := by
      rw [integral_sub (integrable_const _) hiY, integral_const, probReal_univ, one_smul]
    _ ≤ ∫ η, F (ω, η) ∂iid μ := by
      refine integral_mono_ae ((integrable_const _).sub hiY) hiω ?_
      filter_upwards [ht.quasiMeasurePreserving.ae hu] with η hη
      obtain ⟨i, k, -, hs⟩ := endpoint_split_joinRows ω η p q hr hl j
      have hb := hs.trans (add_le_add ((free_le_iff hω _).mp le_rfl i)
        ((free_le_iff hη _).mp le_rfl k))
      change -X - Y η ≤ F (ω, η)
      rw [← neg_add']
      exact (neg_le_neg hb).trans le_sup_left

theorem freeAbsMean_le_twice_scale (hr : 0 < r) (hm : 0 < m) (hrm : r ≤ m) :
    freeAbsMean μ p hr ≤ 2 * costScale μ p hm := by
  rcases hrm.eq_or_lt with rfl | hlt
  · linarith only [freeAbsMean_le_scale hμ hp hr, costScale_pos hμ hp hr]
  obtain ⟨l, hl, rfl⟩ : ∃ l : ℤ, 0 < l ∧ m = r + l :=
    ⟨m - r, sub_pos.mpr hlt, by omega⟩
  have h := (freeLoss_le_endpoint_loss hμ hp hr hl (firstMin μ p hm)).trans
    (endpoint_loss_le hμ hp hm _)
  rw [firstMin_spec hμ hp] at h
  exact (freeAbsMean_le_loss hμ hp hr).trans (mul_le_mul_of_nonneg_left h (by norm_num))

theorem freeAbsMean_short (hm : 0 < m) (hr : 0 < r) (hrm : r ≤ 4 * m) :
    freeAbsMean μ p hr ≤ 16 * costScale μ p hm := by
  have hn : 0 < (4 : ℕ) := by decide
  have h₄ := costScale_mul hμ hp hm hn
  have h := freeAbsMean_le_twice_scale hμ hp hr (mul_pos (Int.natCast_pos.mpr hn) hm)
    (by norm_num; exact hrm)
  norm_num at h₄ h
  linarith only [h, h₄]

end LPP.LowerTail
