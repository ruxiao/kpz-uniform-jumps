module

public import LPP.Shape.Duality
public import LPP.Shape.Contacts
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.Linarith

/-!
# Supporting lines of the actual simplex section

Proved under (B), pp. 2–3 and 30. The slope-zero contact set is
symmetric about the midpoint. In displacement-per-row coordinates
this is reciprocal symmetry. The two supporting coefficients at slope
zero are equal to the diagonal value of the shape. No differentiability
or strict concavity is needed for these conclusions.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace LPP.Landscape
open Shape

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p d v x : ℝ}

/-- Contact directions in horizontal displacement per step. -/
def simplexContacts (μ : Measure ℝ) [IsProbabilityMeasure μ] (d : ℝ) : Set ℝ :=
  {v | v ∈ Icc (0 : ℝ) 1 ∧ simplex μ v - d * v = intercept (simplex μ) d}

variable (hμ : ConditionB μ)
include hμ

theorem diagonal_support (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
    simplex μ u ≤ simplex μ (1 / 2) + 0 * (u - 1 / 2) := by
  simpa using isMaxOn_iff.mp
    (isMaxOn_half (simplex_concave hμ) (simplex_symmetric hμ)) u hu

theorem diagonal_intercept : intercept (simplex μ) 0 = simplex μ (1 / 2) :=
  intercept_zero (simplex_concave hμ) (simplex_symmetric hμ)

theorem diagonal_label : label μ 0 = simplex μ (1 / 2) := by
  rw [label, zero_add, diagonal_intercept hμ]

theorem diagonal_price : price μ (simplex μ (1 / 2)) = simplex μ (1 / 2) := by
  rw [← diagonal_label hμ, price_label hμ, label, zero_add]

theorem diagonal_above_mean : (∫ x, x ∂μ) < simplex μ (1 / 2) :=
  (mean_lt_label hμ 0).trans_eq (diagonal_label hμ)

theorem slope_zero_iff (hp : (∫ x, x ∂μ) < p) :
    Shape.slope μ p = 0 ↔ p = simplex μ (1 / 2) := by
  constructor
  · intro h
    rw [← label_slope hμ hp, h, diagonal_label hμ]
  · rintro rfl
    rw [Shape.slope, diagonal_price hμ, sub_self]

theorem price_fixed_iff (hp : (∫ x, x ∂μ) < p) :
    price μ p = p ↔ p = simplex μ (1 / 2) := by
  rw [← slope_zero_iff hμ hp, Shape.slope, sub_eq_zero, eq_comm]

theorem diagonal_deriv (hdiff : DifferentiableAt ℝ (simplex μ) (1 / 2)) :
    deriv (simplex μ) (1 / 2) = 0 :=
  deriv_half_eq_zero (simplex_concave hμ) (simplex_symmetric hμ) hdiff

theorem diagonal_crossSection : crossSection μ 1 = 2 * simplex μ (1 / 2) := by
  have he := realShape_smul hμ 2 (by norm_num) ((1:ℝ)/2, 1-1/2)
    ⟨by norm_num, by norm_num⟩
  norm_num [Prod.smul_mk] at he
  norm_num [crossSection, simplex]
  exact he

theorem diagonal_lattice :
    g μ (u := ((1, 1) : Site)) ⟨zero_le_one, zero_le_one⟩ = 2 * simplex μ (1 / 2) := by
  rw [← realShape_lattice hμ]
  simpa [crossSection] using diagonal_crossSection hμ

/-- The support supplied by a derivative at an arbitrary interior direction. -/
theorem deriv_contact (hv : v ∈ Ioo (0 : ℝ) 1) (hd : DifferentiableAt ℝ (simplex μ) v) :
    v ∈ simplexContacts μ (deriv (simplex μ) v) := by
  have hv' : v ∈ Icc (0 : ℝ) 1 := ⟨hv.1.le, hv.2.le⟩
  refine ⟨hv', (intercept_eq_of_support hv' ?_).symm⟩
  intro u hu
  rcases lt_trichotomy u v with huv | rfl | hvu
  · have he := (simplex_concave hμ).deriv_le_slope hu hv' huv hd
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr huv)] at he
    linarith only [he]
  · simp
  · have he := (simplex_concave hμ).slope_le_deriv hv' hu hvu hd
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hvu)] at he
    linarith only [he]

theorem intercept_neg (d : ℝ) : intercept (simplex μ) (-d) = label μ d := by
  have hp := mean_lt_label hμ d
  have he : Shape.slope μ (price μ (label μ d)) = -d := by
    rw [Shape.slope, price_price hμ hp, price_label hμ, label]
    ring
  rw [← he, intercept_slope hμ (mean_lt_price hμ hp), price_price hμ hp]

theorem reflect_simplex_contact (hv : v ∈ simplexContacts μ d) :
    1 - v ∈ simplexContacts μ (-d) := by
  refine ⟨⟨sub_nonneg.mpr hv.1.2, sub_le_self _ hv.1.1⟩, ?_⟩
  rw [simplex_symmetric hμ v hv.1, intercept_neg hμ, label, ← hv.2]
  ring

theorem simplex_contact_symmetry :
    1 - v ∈ simplexContacts μ (-d) ↔ v ∈ simplexContacts μ d := by
  refine ⟨fun hv ↦ ?_, reflect_simplex_contact hμ⟩
  simpa using reflect_simplex_contact hμ hv

theorem half_mem_simplexContacts : (1:ℝ)/2 ∈ simplexContacts μ 0 :=
  ⟨by constructor <;> norm_num, by rw [diagonal_intercept hμ, zero_mul, sub_zero]⟩

/-- The diagonal contact interval could be a singleton. -/
theorem diagonal_simplex_interval :
    ∃ a ∈ Ioc (0:ℝ) (1/2), simplexContacts μ 0 = Icc a (1-a) := by
  let S := simplexContacts μ 0
  have he (u : ℝ) : u ∈ S ↔ u ∈ Icc (0:ℝ) 1 ∧ simplex μ u = simplex μ (1/2) := by
    simp [S, simplexContacts, diagonal_intercept hμ]
  have hclosed : IsClosed S := by
    have heq : S = Icc (0:ℝ) 1 ∩ simplex μ ⁻¹' {simplex μ (1/2)} :=
      Set.ext fun u ↦ he u
    rw [heq]
    exact (continuousOn_simplex hμ).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hc := isCompact_Icc.of_isClosed_subset hclosed (show S ⊆ Icc (0:ℝ) 1 from fun _ h ↦ h.1)
  obtain ⟨a, ha⟩ := hc.exists_isLeast ⟨_, half_mem_simplexContacts hμ⟩
  have href {u : ℝ} (hu : u ∈ S) : 1 - u ∈ S := by
    simpa only [neg_zero] using reflect_simplex_contact hμ hu
  have ha' := (he a).mp ha.1
  have hpos : 0 < a := by
    refine lt_of_le_of_ne ha'.1.1 ?_
    intro haz
    have ha₀ : simplex μ 0 = (∫ x, x ∂μ) := by
      simpa [simplex, crossSection] using crossSection_zero hμ
    exact (diagonal_above_mean hμ).ne (ha₀.symm.trans (haz.symm ▸ ha'.2))
  refine ⟨a, ⟨hpos, ha.2 (half_mem_simplexContacts hμ)⟩, Subset.antisymm ?_ ?_⟩
  · intro u hu
    exact ⟨ha.2 hu, by linarith only [ha.2 (href hu)]⟩
  · have hconv : Convex ℝ S := by
      intro u hu v hv t r ht hr htr
      have hu' := (he u).mp hu
      have hv' := (he v).mp hv
      have hw := (convex_Icc (0:ℝ) 1) hu'.1 hv'.1 ht hr htr
      apply (he _).mpr
      refine ⟨hw, le_antisymm ?_ ?_⟩
      · simpa using diagonal_support hμ _ hw
      · have hle := (simplex_concave hμ).2 hu'.1 hv'.1 ht hr htr
        rwa [hu'.2, hv'.2, ← add_smul, htr, one_smul] at hle
    exact (convex_iff_ordConnected.mp hconv).out ha.1 (href ha.1)

/-- Swapping the coordinates sends contact displacements to reciprocals
and exchanges the horizontal and vertical prices. -/
theorem reciprocal_contact (hp : (∫ x, x ∂μ) < p) (hx : x ∈ contacts μ p) :
    x⁻¹ ∈ contacts μ (price μ p) := by
  have hx' := contact_pos hμ hp hx
  have he := realShape_smul hμ x⁻¹ (inv_nonneg.mpr hx'.le)
    (1, x) ⟨zero_le_one, hx'.le⟩
  rw [realShape_transpose hμ (z := (1,x)) ⟨zero_le_one, hx'.le⟩] at he
  simp only [Prod.smul_mk, smul_eq_mul, mul_one, inv_mul_cancel₀ hx'.ne', Prod.swap_prod_mk] at he
  change crossSection μ x⁻¹ = x⁻¹ * crossSection μ x at he
  refine ⟨inv_nonneg.mpr hx'.le, ?_⟩
  rw [deficit, price_price hμ hp, he, price_at_contact hx]
  field_simp
  ring

theorem one_mem_diagonal_contacts : (1:ℝ) ∈ contacts μ (simplex μ (1 / 2)) := by
  refine ⟨zero_le_one, ?_⟩
  rw [deficit, diagonal_price hμ, diagonal_crossSection hμ]
  ring

theorem diagonal_contact_interval :
    ∃ a ∈ Ioc (0:ℝ) 1, contacts μ (simplex μ (1 / 2)) = Icc a a⁻¹ := by
  have hp := diagonal_above_mean hμ
  have h₁ := one_mem_diagonal_contacts hμ
  have hr {x : ℝ} (hx : x ∈ contacts μ (simplex μ (1/2))) :
      x⁻¹ ∈ contacts μ (simplex μ (1/2)) := by
    simpa only [diagonal_price hμ] using reciprocal_contact hμ hp hx
  obtain ⟨a, ha⟩ := (contacts_compact hμ hp).exists_isLeast ⟨1, h₁⟩
  have ha' := contact_pos hμ hp ha.1
  refine ⟨a, ⟨ha', ha.2 h₁⟩, Subset.antisymm ?_
    ((convex_iff_ordConnected.mp (contacts_convex hμ hp)).out ha.1 (hr ha.1))⟩
  intro x hx
  have hb := (inv_le_inv₀ (inv_pos.mpr (contact_pos hμ hp hx)) ha').mpr (ha.2 (hr hx))
  exact ⟨ha.2 hx, by simpa only [inv_inv] using hb⟩

end LPP.Landscape
