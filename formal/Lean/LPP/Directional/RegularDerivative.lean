module

public import LPP.Directional.RegularHolder

/-!
# Differentiability and Hölder continuity of the derivative of the shape, p. 50
-/

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace LPP.Shape

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p q x y a b : ℝ}
variable (hμ : ConditionB μ) (hsub : SublevelLower μ)

include hμ hsub

theorem supportsCross_unique (hx : 0 < x) (hp : SupportsCross μ x p)
    (hq : SupportsCross μ x q) : p = q := by
  obtain ⟨_, _, h⟩ := supportsCross_holder hμ hsub hx le_rfl
  simpa [sub_eq_zero] using h (left_mem_Icc.mpr le_rfl) (left_mem_Icc.mpr le_rfl) hp hq

theorem SupportsCross.hasDerivAt (hp : SupportsCross μ x p) (hx : 0 < x) :
    HasDerivAt (crossSection μ) p x := by
  obtain ⟨l, r, hl, hr, hleft, hright⟩ := exists_supporting_derivs hμ hx
  rw [supportsCross_unique hμ hsub hx hl hp] at hleft
  rw [supportsCross_unique hμ hsub hx hr hp] at hright
  simpa only [Iic_union_Ici, hasDerivWithinAt_univ] using
    hleft.Iic_of_Iio.union hright.Ici_of_Ioi

theorem differentiableAt_crossSection (hx : 0 < x) :
    DifferentiableAt ℝ (crossSection μ) x := by
  obtain ⟨_, hp⟩ := exists_supportsCross hμ hx
  exact (hp.hasDerivAt hμ hsub hx).differentiableAt

theorem deriv_crossSection_supports (hx : 0 < x) :
    SupportsCross μ x (deriv (crossSection μ) x) := by
  obtain ⟨_, hp⟩ := exists_supportsCross hμ hx
  rwa [(hp.hasDerivAt hμ hsub hx).deriv]

theorem mean_lt_deriv_crossSection (hx : 0 < x) :
    (∫ t, t ∂μ) < deriv (crossSection μ) x :=
  (deriv_crossSection_supports hμ hsub hx).mean_lt hμ

theorem deriv_crossSection_holder (ha : 0 < a) (hab : a ≤ b) :
    ∃ K : ℝ, 0 < K ∧ ∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
      |deriv (crossSection μ) x - deriv (crossSection μ) y| ≤ K * √|x - y| := by
  obtain ⟨K, hK, h⟩ := supportsCross_holder hμ hsub ha hab
  exact ⟨K, hK, fun _ hx _ hy => h hx hy
    (deriv_crossSection_supports hμ hsub (ha.trans_le hx.1))
    (deriv_crossSection_supports hμ hsub (ha.trans_le hy.1))⟩


/-- The contacts at a given label are exactly the positive abscissae at
which the derivative takes that value. -/
theorem mem_contacts_iff_deriv (hp : (∫ t, t ∂μ) < p) :
    x ∈ contacts μ p ↔ 0 < x ∧ deriv (crossSection μ) x = p := by
  constructor
  · intro hx
    have hx' := contact_pos hμ hp hx
    exact ⟨hx', ((supportsCross_of_contact hμ hp hx).hasDerivAt hμ hsub hx').deriv⟩
  · rintro ⟨hx, rfl⟩
    exact (deriv_crossSection_supports hμ hsub hx).contact hx.le

theorem contact_strict_order (hp : (∫ t, t ∂μ) < p) (hpq : p < q)
    (hx : x ∈ contacts μ p) (hy : y ∈ contacts μ q) : y < x := by
  refine lt_of_le_of_ne (contact_order hμ hp hpq hx hy) ?_
  rintro rfl
  exact hpq.ne (((mem_contacts_iff_deriv hμ hsub hp).mp hx).2.symm.trans
    ((mem_contacts_iff_deriv hμ hsub (hp.trans hpq)).mp hy).2)

end LPP.Shape
