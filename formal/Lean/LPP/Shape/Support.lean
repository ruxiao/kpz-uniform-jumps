module

public import LPP.Shape.Limit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# The supporting planes and their contacts, pp. 30–31

All prices with horizontal coefficient at least p₀ above the mean can be
computed using the same compact interval of displacements.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal

namespace LPP.Shape

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p q p₀ x R : ℝ}

theorem crossSection_atTop (hμ : ConditionB μ) :
    Tendsto (fun x => crossSection μ x / x) atTop (𝓝 (∫ t, t ∂μ)) := by
  have hi : Tendsto (fun x : ℝ => ((1 : ℝ), x⁻¹)) atTop (𝓝[Ici 0] ((1 : ℝ), (0 : ℝ))) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.prodMk_nhds tendsto_inv_atTop_zero, ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx using
      ⟨zero_le_one, (inv_pos.mpr hx).le⟩
  rw [← realShape_unit hμ]
  refine (((continuousOn_realShape hμ) (1,0) ⟨zero_le_one,le_rfl⟩).tendsto.comp hi).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have he := realShape_smul hμ x⁻¹ (inv_pos.mpr hx).le (x,1) ⟨hx.le, zero_le_one⟩
  simpa [Function.comp_def, crossSection, Prod.smul_mk, hx.ne', div_eq_inv_mul] using he

/-- A common cutoff. The strict inequality outside it excludes every maximizer. -/
theorem contact_cutoff (hμ : ConditionB μ) (hp₀ : (∫ t, t ∂μ) < p₀) :
    ∃ R : ℝ, 0 < R ∧ ∀ p, p₀ ≤ p → ∀ x, R ≤ x →
      crossSection μ x - p * x < crossSection μ 0 := by
  obtain ⟨R, hR⟩ := eventually_atTop.1 ((crossSection_atTop hμ).eventually_lt_const hp₀)
  refine ⟨max R 1, lt_of_lt_of_le zero_lt_one (le_max_right ..), ?_⟩
  intro p hp x hx
  have hxp := zero_lt_one.trans_le ((le_max_right R 1).trans hx)
  have h := (div_lt_iff₀ hxp).mp ((hR x ((le_max_left ..).trans hx)).trans_le hp)
  exact (sub_neg.mpr h).trans_le (realShape_mem hμ (z := (0,1)) ⟨le_rfl, zero_le_one⟩).1

theorem price_max (hμ : ConditionB μ) (hp : (∫ t, t ∂μ) < p) :
    IsGreatest ((fun x => crossSection μ x - p*x) '' Ici 0) (price μ p) := by
  obtain ⟨R, hR, hcut⟩ := contact_cutoff hμ hp
  have hc : ContinuousOn (fun x => crossSection μ x - p*x) (Icc 0 R) :=
    ((continuousOn_crossSection hμ).mono Icc_subset_Ici_self).sub
      (continuousOn_const.mul continuousOn_id)
  obtain ⟨x, hx, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hR.le) hc
  have hm := isMaxOn_iff.mp hmax
  have hg : IsGreatest ((fun x => crossSection μ x - p*x) '' Ici 0)
      (crossSection μ x - p*x) := by
    refine ⟨⟨x,hx.1,rfl⟩, ?_⟩
    rintro _ ⟨y,hy,rfl⟩
    rcases le_total y R with h | h
    · exact hm y ⟨hy,h⟩
    exact (hcut p le_rfl y h).le.trans (by simpa using hm 0 ⟨le_rfl,hR.le⟩)
  rwa [price, hg.csSup_eq]

theorem le_price (hμ : ConditionB μ) (hp : (∫ t, t ∂μ) < p) (hx : 0 ≤ x) :
    crossSection μ x - p*x ≤ price μ p := (price_max hμ hp).2 ⟨x,hx,rfl⟩

theorem price_at_contact (hx : x ∈ contacts μ p) :
    price μ p = crossSection μ x - p*x := by
  have hh := hx.2
  unfold deficit at hh
  linarith

theorem contacts_nonempty (hμ : ConditionB μ) (hp : (∫ t, t ∂μ) < p) :
    (contacts μ p).Nonempty := by
  obtain ⟨x,hx,he⟩ := (price_max hμ hp).1
  exact ⟨x,hx, by unfold deficit; dsimp at he; linarith⟩

theorem price_supports (hμ : ConditionB μ) (hp : (∫ t, t ∂μ) < p)
    (z : ℝ × ℝ) (hz : 0 ≤ z) :
    realShape μ z ≤ p*z.1 + price μ p*z.2 := by
  rcases z with ⟨x,y⟩
  have hx : 0 ≤ x := hz.1
  have hy : 0 ≤ y := hz.2
  change realShape μ (x,y) ≤ p*x + price μ p*y
  rcases hy.eq_or_lt with rfl | hy
  · have he := realShape_smul hμ x hx (1,0) ⟨zero_le_one, le_rfl⟩
    rw [realShape_unit hμ] at he
    simpa [Prod.smul_mk, mul_comm x] using he.le.trans (mul_le_mul_of_nonneg_left hp.le hx)
  have he := realShape_smul hμ y hy.le (x/y,1) ⟨div_nonneg hx hy.le, zero_le_one⟩
  rw [show y • ((x/y,1) : ℝ × ℝ) = (x,y) by
    simp [Prod.smul_mk, mul_div_cancel₀ _ hy.ne']] at he
  rw [he]
  have h := mul_le_mul_of_nonneg_left (le_price hμ hp (div_nonneg hx hy.le)) hy.le
  rw [mul_sub, mul_left_comm y p, mul_div_cancel₀ _ hy.ne'] at h
  unfold crossSection at h
  linarith

theorem price_lattice (hμ : ConditionB μ) (hp : (∫ t, t ∂μ) < p)
    {u : Site} (hu : 0 ≤ u) :
    g μ hu ≤ p*u.1 + price μ p*u.2 := by
  rw [← realShape_lattice hμ _ hu]
  exact price_supports hμ hp _ ⟨Int.cast_nonneg hu.1, Int.cast_nonneg hu.2⟩

theorem price_antitone (hμ : ConditionB μ) : AntitoneOn (price μ) (Ioi (∫ t, t ∂μ)) := by
  intro p hp q hq hpq
  obtain ⟨x,hx⟩ := contacts_nonempty hμ hq
  rw [price_at_contact hx]
  exact (sub_le_sub_left (mul_le_mul_of_nonneg_right hpq hx.1) _).trans (le_price hμ hp hx.1)

theorem contacts_bounded (hμ : ConditionB μ) (hp₀ : (∫ t, t ∂μ) < p₀) :
    ∃ R : ℝ, 0 < R ∧ ∀ p, p₀ ≤ p → contacts μ p ⊆ Icc 0 R := by
  obtain ⟨R,hR,hcut⟩ := contact_cutoff hμ hp₀
  refine ⟨R,hR,fun p hp x hx => ⟨hx.1, le_of_not_gt fun h => ?_⟩⟩
  have ht := le_price hμ (hp₀.trans_le hp) (le_refl 0)
  rw [price_at_contact hx, mul_zero, sub_zero] at ht
  exact (hcut p hp x h.le).not_ge ht

end LPP.Shape
