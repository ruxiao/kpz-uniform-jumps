module

public import LPP.LowerTail.SteinKernel
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Tactic.Linarith

/-!
# The clipped single-weight integration identity, p. 40

A site may be visited, avoided, or both. In the latter case the value as a
function of its weight is the maximum of a constant and an affine function
of slope one. The exceptional equality weight and the two interval endpoints
are null sets. Constants on the other side of the maximum need no endpoint
exception, even when their value is an endpoint.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal

namespace LPP.LowerTail

/-- The primitive of the indicator of the clipping interval, zero to its left. -/
def steinClip (a b t : ℝ) : ℝ := max (min t b - a) 0

theorem steinClip_eq_integral (a b t : ℝ) :
    steinClip a b t = ∫ u in Iic t, (Icc a b).indicator (fun _ ↦ (1 : ℝ)) u := by
  have he : Icc a b ∩ Iic t = Icc a (min t b) := by
    ext u
    simp only [mem_inter_iff, mem_Icc, mem_Iic, le_min_iff]
    tauto
  rw [integral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc, he,
    setIntegral_const, Real.volume_real_Icc, smul_eq_mul, mul_one]
  rfl

theorem steinClip_nonneg (a b t : ℝ) : 0 ≤ steinClip a b t := le_max_right _ _

theorem steinClip_le (a b t : ℝ) : steinClip a b t ≤ max (b - a) 0 :=
  max_le_max (sub_le_sub (min_le_right _ _) le_rfl) le_rfl

theorem lipschitzWith_steinClip (a b : ℝ) : LipschitzWith 1 (steinClip a b) := by
  have h : LipschitzWith 1 (fun t : ℝ ↦ t - a) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    simp only [Real.dist_eq, NNReal.coe_one, one_mul, sub_sub_sub_cancel_right, le_refl]
  unfold steinClip
  simpa only [one_mul, Function.comp_def, id_eq] using
    (h.comp (LipschitzWith.id.min_const b)).max_const 0

theorem hasDerivAt_steinClip {a b t : ℝ} (ha : t ≠ a) (hb : t ≠ b) :
    HasDerivAt (steinClip a b) (if t ∈ Icc a b then 1 else 0) t := by
  rcases ha.lt_or_gt with h | h
  · rw [ite_eq_right (fun hx ↦ h.not_ge hx.1)]
    refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds h] with u hu
    exact max_eq_right (sub_nonpos.mpr ((min_le_left _ _).trans hu.le))
  rcases hb.lt_or_gt with h' | h'
  · rw [ite_eq_left (show t ∈ Icc a b from ⟨h.le, h'.le⟩)]
    refine ((hasDerivAt_id' t).sub_const a).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds h, gt_mem_nhds h'] with u hua hub
    simp only [steinClip, min_eq_left hub.le, max_eq_left (sub_nonneg.mpr hua.le)]
  rw [ite_eq_right (fun hx ↦ h'.not_ge hx.2)]
  refine (hasDerivAt_const t (max (b - a) 0)).congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds h'] with u hu
  simp only [steinClip, min_eq_right hu.le]

theorem hasDerivAt_steinClip_max {a b c d x : ℝ}
    (ha : x + d ≠ a) (hb : x + d ≠ b) (hc : x + d ≠ c) :
    HasDerivAt (fun t ↦ steinClip a b (max c (t + d)))
      (if c < x + d ∧ max c (x + d) ∈ Icc a b then 1 else 0) x := by
  rcases hc.lt_or_gt with h | h
  · rw [ite_eq_right (fun hh ↦ h.not_gt hh.1)]
    refine (hasDerivAt_const x (steinClip a b c)).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds (show x < c - d by linarith)] with t ht
    rw [max_eq_left (show t + d ≤ c by linarith)]
  simp only [h, true_and, max_eq_right h.le]
  refine (HasDerivAt.comp_add_const x d (hasDerivAt_steinClip ha hb)).congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds (show c - d < x by linarith)] with t ht
  rw [max_eq_right (show c ≤ t + d by linarith)]

end LPP.LowerTail

namespace LPP.ConditionB

open LPP.LowerTail

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] (h : ConditionB μ)

private theorem affine_lipschitz (d : ℝ) : LipschitzWith 1 (fun x : ℝ ↦ x + d) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simp

include h in
private theorem ae_affine_ne (d a : ℝ) : ∀ᵐ x ∂μ, x + d ≠ a := by
  have := h.nullSingleton
  exact (μ.ae_ne (a - d)).mono fun _ he h' ↦ he (eq_sub_of_add_eq h')

/-- Both classes of paths are present. The strict inequality selects the
affine branch. Ties are null under (B). -/
theorem integral_steinClip_max (a b c d : ℝ) :
    (∫ x, steinClip a b (max c (x + d)) * (2 * cdf μ x - 1) ∂μ) =
      ∫ x, if c < x + d ∧ max c (x + d) ∈ Icc a b then h.steinTau x else 0 ∂μ := by
  have hl := (lipschitzWith_steinClip a b).comp ((affine_lipschitz d).const_max c)
  have hg : AbsolutelyContinuousOnInterval (fun x ↦ steinClip a b (max c (x + d))) 0 1 :=
    hl.lipschitzOnWith.absolutelyContinuousOnInterval
  rw [h.integral_stein hg]
  apply integral_congr_ae
  filter_upwards [h.ae_affine_ne d a, h.ae_affine_ne d b, h.ae_affine_ne d c] with x ha hb hc
  rw [(hasDerivAt_steinClip_max ha hb hc).deriv]
  split <;> simp

/-- All paths visit the site. -/
theorem integral_steinClip_affine (a b d : ℝ) :
    (∫ x, steinClip a b (x + d) * (2 * cdf μ x - 1) ∂μ) =
      ∫ x, if x + d ∈ Icc a b then h.steinTau x else 0 ∂μ := by
  have hl := (lipschitzWith_steinClip a b).comp (affine_lipschitz d)
  have hg : AbsolutelyContinuousOnInterval (fun x ↦ steinClip a b (x + d)) 0 1 :=
    hl.lipschitzOnWith.absolutelyContinuousOnInterval
  rw [h.integral_stein hg]
  apply integral_congr_ae
  filter_upwards [h.ae_affine_ne d a, h.ae_affine_ne d b] with x ha hb
  rw [(HasDerivAt.comp_add_const x d (hasDerivAt_steinClip ha hb)).deriv]
  split <;> simp

include h in
/-- All paths avoid the site. -/
theorem integral_steinClip_const (a b c : ℝ) :
    (∫ x, steinClip a b c * (2 * cdf μ x - 1) ∂μ) = 0 := by
  rw [integral_const_mul, h.integral_cdf_centered, mul_zero]

/-- When the same path is tested after changing a single weight, a visiting
path gains the full change and an avoiding path has unchanged value. These
two inequalities on a full-measure set suffice for the identity, without
assuming either path class attains a separate maximum. -/
theorem integral_steinClip_visit {U : ℝ → ℝ} {V G : Set ℝ} (a b : ℝ)
    (hg : ∀ᵐ x ∂μ, x ∈ G)
    (hv : ∀ x ∈ G, x ∈ V → ∀ y ∈ G, U x + (y - x) ≤ U y)
    (ha : ∀ x ∈ G, x ∉ V → ∀ y ∈ G, U x ≤ U y) :
    (∫ x, steinClip a b (U x) * (2 * cdf μ x - 1) ∂μ) =
      ∫ x, (V ∩ U ⁻¹' Icc a b).indicator h.steinTau x ∂μ := by
  classical
  by_cases hv' : ∃ v ∈ G, v ∈ V
  · obtain ⟨v, hvg, hvv⟩ := hv'
    let d := U v - v
    have hd (x : ℝ) (hx : x ∈ G) : x + d ≤ U x := by
      dsimp only [d]
      linarith only [hv v hvg hvv x hx]
    have he (x : ℝ) (hx : x ∈ G) (h : x ∈ V) : U x = x + d := by
      apply le_antisymm _ (hd x hx)
      dsimp only [d]
      linarith only [hv x hx h v hvg]
    by_cases ha' : ∃ w ∈ G, w ∉ V
    · obtain ⟨w, hwg, hwv⟩ := ha'
      have hw := ha w hwg hwv
      have he' (x : ℝ) (hx : x ∈ G) (h : x ∉ V) : U x = U w :=
        le_antisymm (ha x hx h w hwg) (hw x hx)
      have hmax (x : ℝ) (hx : x ∈ G) : U x = max (U w) (x + d) := by
        refine le_antisymm ?_ (max_le (hw x hx) (hd x hx))
        by_cases h : x ∈ V
        · exact (he x hx h).trans_le (le_max_right _ _)
        · exact (he' x hx h).trans_le (le_max_left _ _)
      refine Eq.trans ?_ ((h.integral_steinClip_max a b (U w) d).trans ?_)
      · exact integral_congr_ae (hg.mono fun x hx ↦ by simp only [hmax x hx])
      apply integral_congr_ae
      filter_upwards [hg, h.ae_affine_ne d (U w)] with x hx hne
      have hvis : x ∈ V ↔ U w < x + d := by
        constructor
        · exact fun h ↦ lt_of_le_of_ne ((hw x hx).trans_eq (he x hx h)) hne.symm
        · intro h
          by_contra h'
          exact h.not_ge ((hd x hx).trans_eq (he' x hx h'))
      simp only [indicator, mem_inter_iff, mem_preimage, hvis, hmax x hx]
    · have hall (x : ℝ) (hx : x ∈ G) : x ∈ V := by
        by_contra h
        exact ha' ⟨x, hx, h⟩
      refine Eq.trans ?_ ((h.integral_steinClip_affine a b d).trans ?_)
      · exact integral_congr_ae (hg.mono fun x hx ↦ by simp only [he x hx (hall x hx)])
      apply integral_congr_ae
      filter_upwards [hg] with x hx
      simp only [indicator, mem_inter_iff, mem_preimage, hall x hx, true_and, he x hx (hall x hx)]
  · have hnone (x : ℝ) (hx : x ∈ G) : x ∉ V := fun h ↦ hv' ⟨x, hx, h⟩
    obtain ⟨w, hw⟩ := hg.exists
    have he (x : ℝ) (hx : x ∈ G) : U x = U w :=
      le_antisymm (ha x hx (hnone x hx) w hw) (ha w hw (hnone w hw) x hx)
    refine Eq.trans ?_ ((h.integral_steinClip_const a b (U w)).trans ?_)
    · exact integral_congr_ae (hg.mono fun x hx ↦ by simp only [he x hx])
    symm
    rw [← integral_zero ℝ ℝ (μ := μ)]
    apply integral_congr_ae
    filter_upwards [hg] with x hx
    simp [indicator, hnone x hx]

end LPP.ConditionB

