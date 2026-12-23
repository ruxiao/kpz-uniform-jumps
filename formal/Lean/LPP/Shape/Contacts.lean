module

public import LPP.Shape.Support
public import LPP.Shape.Strict
import Mathlib.Tactic.Linarith

/-! # Compactness of the contact interval and local control of the price, p. 30 -/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped NNReal

namespace LPP.Shape
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p q x y : ℝ}

theorem contact_order (hμ : ConditionB μ) (hp : (∫ t, t ∂μ) < p)
    (hpq : p < q) (hx : x ∈ contacts μ p) (hy : y ∈ contacts μ q) : y ≤ x := by
  have h₁ := le_price hμ hp hy.1
  have h₂ := le_price hμ (hp.trans hpq) hx.1
  rw [price_at_contact hx] at h₁
  rw [price_at_contact hy] at h₂
  apply le_of_not_gt
  intro h
  linarith only [h₁, h₂, mul_pos (sub_pos.mpr hpq) (sub_pos.mpr h)]

theorem contact_pos (hμ : ConditionB μ) (hp : (∫ t, t ∂μ) < p)
    (hx : x ∈ contacts μ p) : 0 < x := by
  refine lt_of_le_of_ne hx.1 fun he => ?_
  have hb := (strict_plane hμ (price_supports hμ hp)).2
  rw [price_at_contact hx, ← he, crossSection_zero hμ, mul_zero, sub_zero] at hb
  exact lt_irrefl _ hb

theorem compact_contact_range (hμ : ConditionB μ) (hp : (∫ t, t ∂μ) < p) (hpq : p ≤ q) :
    ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧ ∀ r ∈ Icc p q, contacts μ r ⊆ Icc a b := by
  obtain ⟨a,ha⟩ := contacts_nonempty hμ ((hp.trans_le hpq).trans (lt_add_one q))
  obtain ⟨b, -, hb⟩ := contacts_bounded hμ hp
  refine ⟨a, b, contact_pos hμ ((hp.trans_le hpq).trans (lt_add_one q)) ha,
    (hb _ (hpq.trans (lt_add_one q).le) ha).2, ?_⟩
  intro r hr x hx
  exact ⟨contact_order hμ (hp.trans_le hr.1) (hr.2.trans_lt (lt_add_one q)) hx ha,
    (hb r hr.1 hx).2⟩

theorem contacts_closed (hμ : ConditionB μ) (p : ℝ) : IsClosed (contacts μ p) := by
  have hc : ContinuousOn (deficit μ p) (Ici 0) :=
    ((continuousOn_const.mul continuousOn_id).add continuousOn_const).sub
      (continuousOn_crossSection hμ)
  exact hc.preimage_isClosed_of_isClosed isClosed_Ici (isClosed_singleton (x := 0))

theorem contacts_compact (hμ : ConditionB μ) (hp : (∫ t, t ∂μ) < p) :
    IsCompact (contacts μ p) := by
  obtain ⟨b, -, hb⟩ := contacts_bounded hμ hp
  exact isCompact_Icc.of_isClosed_subset (contacts_closed hμ p) (hb _ le_rfl)

theorem contacts_convex (hμ : ConditionB μ) (hp : (∫ t, t ∂μ) < p) :
    Convex ℝ (contacts μ p) := by
  intro x hx y hy a b ha hb hab
  have hz := add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1)
  refine ⟨hz, le_antisymm ?_ ?_⟩
  · have hc := (crossSection_concave hμ).2 hx.1 hy.1 ha hb hab
    have he := hx.2
    have he' := hy.2
    unfold deficit at he he' ⊢
    simp only [smul_eq_mul] at hc ⊢
    linarith only [hc, congrArg (a * ·) he, congrArg (b * ·) he',
      congrArg (· * price μ p) hab]
  · unfold deficit
    simp only [smul_eq_mul]
    linarith only [le_price hμ hp hz]

theorem price_lipschitz_Ici (hμ : ConditionB μ) (hp : (∫ t, t ∂μ) < p) :
    ∃ K : ℝ≥0, LipschitzOnWith K (price μ) (Ici p) := by
  obtain ⟨R, hR, hcut⟩ := contacts_bounded hμ hp
  have hbound (s t : ℝ) (hs : p ≤ s) (ht : p ≤ t) :
      price μ s - price μ t ≤ R * |s-t| := by
    obtain ⟨x,hx⟩ := contacts_nonempty hμ (hp.trans_le hs)
    rw [price_at_contact hx]
    have h := mul_le_mul (show t - s ≤ |s-t| from neg_sub s t ▸ neg_le_abs (s - t))
      (hcut s hs hx).2 hx.1 (abs_nonneg _)
    linarith only [h, le_price hμ (hp.trans_le ht) hx.1]
  refine ⟨⟨R,hR.le⟩, LipschitzOnWith.of_dist_le_mul fun s hs t ht => ?_⟩
  rw [Real.dist_eq, Real.dist_eq, abs_le]
  exact ⟨by have hb := hbound t s ht hs; rw [abs_sub_comm] at hb; change -(R * _) ≤ _; linarith,
    hbound s t hs ht⟩

end LPP.Shape
