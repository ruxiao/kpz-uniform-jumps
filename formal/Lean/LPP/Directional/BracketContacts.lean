module

public import LPP.Landscape.ActualBusemann
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Separation of contact intervals, p. 51

The map from displacement per row to displacement per step identifies the
two contact sets. At points of differentiability a supporting slope is unique.
The separation argument only needs strict order for the label pairs being used.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology

namespace LPP.Directional
open Shape Landscape

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p q v x y : ℝ}

def fraction (x : ℝ) : ℝ := x / (x+1)

theorem fraction_strict (hx : 0 ≤ x) (hxy : x < y) : fraction x < fraction y := by
  unfold fraction
  rw [div_lt_div_iff₀ (by positivity) (by linarith)]
  linarith

theorem fraction_mem (hx : 0 < x) : fraction x ∈ Ioo (0:ℝ) 1 :=
  ⟨div_pos hx (by positivity), (div_lt_one (by positivity : 0 < x+1)).mpr (lt_add_one x)⟩

variable (hμ : ConditionB μ)
include hμ

theorem fraction_contact_iff (hp : (∫ t, t ∂μ) < p) (hx : 0 ≤ x) :
    fraction x ∈ simplexContacts μ (Shape.slope μ p) ↔ x ∈ contacts μ p := by
  have ht : 0 < x+1 := by positivity
  have hv : fraction x ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg hx ht.le, (div_le_one ht).mpr (lt_add_one x).le⟩
  have he := realShape_smul hμ (x+1) ht.le (fraction x, 1 - fraction x)
    ⟨hv.1, sub_nonneg.mpr hv.2⟩
  have hvx : (x+1) * fraction x = x := mul_div_cancel₀ _ ht.ne'
  rw [show (x+1) • ((fraction x, 1 - fraction x) : ℝ × ℝ) = (x,1) by
    simp [Prod.smul_mk, mul_sub, hvx]] at he
  change crossSection μ x = (x+1) * simplex μ (fraction x) at he
  have hh : (x+1) *
      (simplex μ (fraction x) - Shape.slope μ p * fraction x - price μ p) =
      -deficit μ p x := by
    rw [mul_sub, mul_sub, ← he, mul_left_comm _ (Shape.slope μ p), hvx, Shape.slope, deficit]
    ring
  simp only [simplexContacts, contacts, mem_ofPred_eq, hx, hv, true_and, intercept_slope hμ hp]
  rw [← sub_eq_zero, ← mul_eq_zero_iff_left ht.ne', hh, neg_eq_zero]

theorem simplex_contact_interior (hp : (∫ t, t ∂μ) < p)
    (hv : v ∈ simplexContacts μ (Shape.slope μ p)) : v ∈ Ioo (0:ℝ) 1 := by
  have he := hv.2
  rw [intercept_slope hμ hp, Shape.slope] at he
  constructor
  · refine lt_of_le_of_ne hv.1.1 fun h => ?_
    rw [← h, simplex, sub_zero, mul_zero, sub_zero] at he
    change crossSection μ 0 = price μ p at he
    exact (mean_lt_price hμ hp).ne ((crossSection_zero hμ).symm.trans he)
  · refine lt_of_le_of_ne hv.1.2 fun h => ?_
    rw [h, simplex, sub_self, realShape_unit hμ, mul_one] at he
    linarith only [hp, he]

theorem simplex_contacts_image (hp : (∫ t, t ∂μ) < p) :
    simplexContacts μ (Shape.slope μ p) = fraction '' contacts μ p := by
  ext v
  constructor
  · intro hv
    have hv' := simplex_contact_interior hμ hp hv
    have hpv := sub_pos.mpr hv'.2
    have hx := (div_pos hv'.1 hpv).le
    have he : fraction (v/(1-v)) = v := by
      unfold fraction
      rw [div_eq_iff (by positivity : v/(1-v)+1 ≠ 0)]
      field_simp
      ring
    exact ⟨_, (fraction_contact_iff hμ hp hx).mp (he.symm ▸ hv), he⟩
  · rintro ⟨x,hx,rfl⟩
    exact (fraction_contact_iff hμ hp hx.1).mpr hx

theorem simplex_contacts_compact (hp : (∫ t, t ∂μ) < p) :
    IsCompact (simplexContacts μ (Shape.slope μ p)) := by
  rw [simplex_contacts_image hμ hp]
  exact (contacts_compact hμ hp).image_of_continuousOn
    (continuousOn_id.div (continuousOn_id.add continuousOn_const)
      fun t ht => (add_pos_of_nonneg_of_pos ht.1 zero_lt_one).ne')

theorem simplex_contacts_nonempty (hp : (∫ t, t ∂μ) < p) :
    (simplexContacts μ (Shape.slope μ p)).Nonempty := by
  rw [simplex_contacts_image hμ hp]
  exact (contacts_nonempty hμ hp).image _

theorem contact_separator (hp : (∫ t, t ∂μ) < p) (hpq : p < q)
    (ho : ∀ a ∈ contacts μ p, ∀ b ∈ contacts μ q, b < a) :
    ∃ c : ℝ, simplexContacts μ (Shape.slope μ q) ⊆ Iio c ∧
      simplexContacts μ (Shape.slope μ p) ⊆ Ioi c := by
  have hq := hp.trans hpq
  obtain ⟨a,ha⟩ := (contacts_compact hμ hp).exists_isLeast (contacts_nonempty hμ hp)
  obtain ⟨b,hb⟩ := (contacts_compact hμ hq).exists_isGreatest (contacts_nonempty hμ hq)
  obtain ⟨c,hbc,hca⟩ := exists_between (fraction_strict hb.1.1 (ho a ha.1 b hb.1))
  rw [simplex_contacts_image hμ hp, simplex_contacts_image hμ hq]
  refine ⟨c, ?_, ?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    rcases (hb.2 hx).eq_or_lt with rfl | h
    · exact hbc
    exact (fraction_strict hx.1 h).trans hbc
  · rintro _ ⟨x,hx,rfl⟩
    rcases (ha.2 hx).eq_or_lt with rfl | h
    · exact hca
    exact hca.trans (fraction_strict ha.1.1 h)

theorem deriv_crossSection_contact (hp : (∫ t, t ∂μ) < p) (hx : x ∈ contacts μ p)
    (hd : DifferentiableAt ℝ (crossSection μ) x) : deriv (crossSection μ) x = p := by
  have hm : IsLocalMax (fun t => crossSection μ t - p*t) x := by
    filter_upwards [lt_mem_nhds (contact_pos hμ hp hx)] with t ht
    exact (le_price hμ hp ht.le).trans_eq (price_at_contact hx)
  have he := hm.deriv_eq_zero
  rw [(hd.hasDerivAt.fun_sub ((hasDerivAt_id' x).const_mul p)).deriv, mul_one] at he
  exact sub_eq_zero.mp he

theorem strict_contact_order (hp : (∫ t, t ∂μ) < p) (hpq : p < q)
    (hd : ∀ t, 0 < t → DifferentiableAt ℝ (crossSection μ) t) :
    ∀ a ∈ contacts μ p, ∀ b ∈ contacts μ q, b < a := by
  intro a ha b hb
  refine lt_of_le_of_ne (contact_order hμ hp hpq ha hb) ?_
  rintro rfl
  have h := hd _ (contact_pos hμ hp ha)
  exact hpq.ne ((deriv_crossSection_contact hμ hp ha h).symm.trans
    (deriv_crossSection_contact hμ (hp.trans hpq) hb h))

theorem deriv_simplex_contact (hp : (∫ t, t ∂μ) < p)
    (hv : v ∈ simplexContacts μ (Shape.slope μ p))
    (hd : DifferentiableAt ℝ (simplex μ) v) : deriv (simplex μ) v = Shape.slope μ p := by
  have hv' := simplex_contact_interior hμ hp hv
  have hm : IsLocalMax (fun t => simplex μ t - Shape.slope μ p * t) v := by
    filter_upwards [Ioo_mem_nhds hv'.1 hv'.2] with t ht
    exact ((intercept_max hμ _).2 ⟨t, ⟨ht.1.le,ht.2.le⟩, rfl⟩).trans_eq hv.2.symm
  have he := hm.deriv_eq_zero
  rw [(hd.hasDerivAt.fun_sub ((hasDerivAt_id' v).const_mul (Shape.slope μ p))).deriv, mul_one] at he
  exact sub_eq_zero.mp he

theorem strict_contact_order_simplex (hp : (∫ t, t ∂μ) < p) (hpq : p < q)
    (hd : ∀ t ∈ Ioo (0:ℝ) 1, DifferentiableAt ℝ (simplex μ) t) :
    ∀ a ∈ contacts μ p, ∀ b ∈ contacts μ q, b < a := by
  intro a ha b hb
  refine lt_of_le_of_ne (contact_order hμ hp hpq ha hb) ?_
  rintro rfl
  have hq := hp.trans hpq
  have hv := (fraction_contact_iff hμ hp ha.1).mpr ha
  have hv' := (fraction_contact_iff hμ hq hb.1).mpr hb
  have h := hd _ (simplex_contact_interior hμ hp hv)
  exact (strictMonoOn_slope hμ hp hq hpq).ne ((deriv_simplex_contact hμ hp hv h).symm.trans
    (deriv_simplex_contact hμ hq hv' h))

end LPP.Directional
