import JumpActualSlopeRepresentation

noncomputable section
open Classical MeasureTheory Set LPP.Shape LPP.Landscape LPP.Directional
namespace KpzJumpAudit.FiniteLPP

/-- A low-deficit point for any slope in a fixed compact interval stays
uniformly inside the simplex, and its derivative lies in a possibly
larger deterministic compact slope interval. No strict concavity,
unique contacts, or a uniform curvature estimate is assumed. -/
theorem compact_near_contact_slopes (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : LPP.ConditionB μ)
    (a e : ℝ) (hae : a≤e) :
    ∃ a' e' ε : ℝ,a'≤a ∧ e≤e' ∧ 0<ε ∧
    ∀ d∈Icc a e,∀ x∈Icc (0:ℝ) 1,
      shapeDeficit μ d x≤ε →
      x∈Ioo (0:ℝ) 1 ∧ deriv (simplex μ) x∈Icc a' e' := by
  obtain ⟨u,hu,hdu⟩ := actual_slope_represented μ hμ (e+1)
  obtain ⟨v,hv,hdv⟩ := actual_slope_represented μ hμ (a-1)
  let ℓ := u/2
  let h := (1+v)/2
  have hℓ : ℓ∈Ioo (0:ℝ) 1 := ⟨by unfold ℓ;linarith [hu.1],by unfold ℓ;linarith [hu.2]⟩
  have hh : h∈Ioo (0:ℝ) 1 := ⟨by unfold h;linarith [hv.1],by unfold h;linarith [hv.2]⟩
  let a' := min a (deriv (simplex μ) h)
  let e' := max e (deriv (simplex μ) ℓ)
  let ε := min (u/4) ((1-v)/4)
  have hε : 0<ε := lt_min (by linarith [hu.1]) (by linarith [hv.2])
  refine ⟨a',e',ε,min_le_left _ _,le_max_left _ _,hε,?_⟩
  intro d hd x hx hxlow
  have hleft : ℓ<x := by
    by_contra! H
    have ht := actual_deficit_tangent μ hμ d u x hu hx
    rw [hdu] at ht
    have H' : u-x≥u/2 := by unfold ℓ at H;linarith
    have H'' : 1≤e+1-d := by linarith only [hd.2]
    have Hmul := mul_le_mul H'' H' (by linarith [hu.1]) (by linarith only [H''])
    have h0 := deficit_nonnegative μ hμ d u ⟨hu.1.le,hu.2.le⟩
    have hεu : ε≤u/4 := min_le_left _ _
    nlinarith only [ht,Hmul,h0,hεu,hxlow,hu.1]
  have hright : x<h := by
    by_contra! H
    have ht := actual_deficit_tangent μ hμ d v x hv hx
    rw [hdv] at ht
    have H' : x-v≥(1-v)/2 := by unfold h at H;linarith
    have H'' : 1≤d-(a-1) := by linarith only [hd.1]
    have Hmul := mul_le_mul H'' H' (by linarith [hv.2]) (by linarith only [H''])
    have h0 := deficit_nonnegative μ hμ d v ⟨hv.1.le,hv.2.le⟩
    have hεv : ε≤(1-v)/4 := min_le_right _ _
    nlinarith only [ht,Hmul,h0,hεv,hxlow,hv.2]
  have hxI : x∈Ioo (0:ℝ) 1 := ⟨hℓ.1.trans hleft,hright.trans hh.2⟩
  have hContact (y : ℝ) (hy : y∈Ioo (0:ℝ) 1) :
      shapeDeficit μ (deriv (simplex μ) y) y=0 := by
    have H := (deriv_contact hμ hy ((simplex_regular hμ).1 _ hy)).2
    change simplex μ y-deriv (simplex μ) y*y=intercept (simplex μ) (deriv (simplex μ) y) at H
    unfold shapeDeficit
    linarith only [H]
  have hD₁ : deriv (simplex μ) h≤deriv (simplex μ) x := by
    by_contra! H
    have H' := actual_contact_order μ hμ (deriv (simplex μ) h) (deriv (simplex μ) x)
      h x H ⟨hh.1.le,hh.2.le⟩ hx (hContact h hh) (hContact x hxI)
    exact (not_le_of_gt hright) H'
  have hD₂ : deriv (simplex μ) x≤deriv (simplex μ) ℓ := by
    by_contra! H
    have H' := actual_contact_order μ hμ (deriv (simplex μ) x) (deriv (simplex μ) ℓ)
      x ℓ H hx ⟨hℓ.1.le,hℓ.2.le⟩ (hContact x hxI) (hContact ℓ hℓ)
    exact (not_le_of_gt hleft) H'
  exact ⟨hxI,⟨(min_le_right _ _).trans hD₁,hD₂.trans (le_max_right _ _)⟩⟩

#print axioms compact_near_contact_slopes
end KpzJumpAudit.FiniteLPP
