module

public import LPP.Tube.Mean
public import LPP.Tube.WideLimit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # One choice of the tilt and width for every crossing, pp. 46–47 -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal

namespace LPP.Tube
open LowerTail Shape

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]
  {p₀ p₁ p q c θ d B A ξ M : ℝ} {m : ℤ} {E : Set Piece}

private theorem high_levels (hc : 0 < c) (hd : 1 ≤ d) (ha : 0 < A)
    {D : ℝ} (hD : D ≤ 3*d^4)
    (ht : ∀ z : ℝ, 0 ≤ z → (iid μ).real (above E p q (z * (Real.sqrt D * A))) ≤
      2 * Real.exp (-c*z)) (n : ℕ) :
    (iid μ).real (above E p q (n / ((c/8/d^2)/A))) ≤ 2 * Real.exp (-4*n) := by
  have hd' : 0 < d := by linarith
  have hs : Real.sqrt D ≤ 2*d^2 := by
    refine (Real.sqrt_le_sqrt hD).trans (le_of_sq_le_sq ?_ (by positivity))
    rw [Real.sq_sqrt (by positivity)]
    linarith [show 0 ≤ d^4 by positivity]
  have he : 4*n/c*(Real.sqrt D*A) ≤ n / ((c/8/d^2)/A) := by
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) n)]
  refine (measureReal_mono (above_antitone E p q he)).trans ?_
  have h := ht (4*n/c) (by positivity)
  rwa [show -c*(4*n/c) = -4*n by field_simp] at h

def restBound := 2 + (2 * Real.exp 4) * momentConstant 0

theorem restBound_pos : 0 < restBound := by
  have := momentConstant_pos 0
  unfold restBound
  positivity

theorem remainder_mean (hξ : 0 < ξ)
    (htail : ∀ n : ℕ, (iid μ).real (above E p q (n/ξ)) ≤ 2 * Real.exp (-4*n)) :
    (pieceFactors E p q ξ 0 hξ.le).optional.mean μ ≤ ENNReal.ofReal restBound := by
  let L := 2 * Real.exp 4
  have hl : 1 ≤ L := by
    have := Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 4)
    unfold L
    linarith
  have h₀ : (iid μ).real (above E p q 0) ≤ L := measureReal_le_one.trans hl
  have h₁ : L * (iid μ).real (above E p q 0) ≤ L^2 := by
    rw [sq]; exact mul_le_mul_of_nonneg_left h₀ (zero_le_one.trans hl)
  have hm := piece_mean hξ le_rfl (le_of_eq (mul_zero ξ)) (zero_le_one.trans hl) h₀ h₁ htail
  refine (FactorFamily.mean_optional_le _ _).trans ((add_le_add le_rfl hm).trans_eq ?_)
  have hL : 0 ≤ L := zero_le_one.trans hl
  have hc := momentConstant_pos 0
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by norm_num) (by positivity)]
  simp only [add_zero, mul_zero, Real.exp_zero]
  congr 1
  unfold restBound L
  ring

theorem crossing_mean (hξ : 0 < ξ) (ha : 0 < A) (hd : 1 ≤ d) (hb : ξ*B ≤ M)
    (hlo : ξ * (d^3*A) ≥ M + 8)
    {L : ℝ} (hl : 0 < L) (hsmall : L * momentConstant M ≤ 1/8)
    (hprob : (iid μ).real (above E p q (-(d^3*A))) ≤ min L (L^2/(2*Real.exp 4)))
    (htail : ∀ n : ℕ, (iid μ).real (above E p q (n/ξ)) ≤ 2 * Real.exp (-4*n)) :
    (pieceFactors E p q ξ B hξ.le).mean μ ≤ 1/4 := by
  have hd0 : 0 < d := by linarith
  obtain ⟨h₀,h₁⟩ := le_min_iff.mp hprob
  rw [le_div_iff₀ (by positivity), mul_comm] at h₁
  have he : Real.exp (ξ * (-(d^3*A)+B)) ≤ 1/8 := by
    have hx : ξ * (-(d^3*A)+B) ≤ -8 := by linarith only [hb,hlo]
    refine (Real.exp_le_exp.mpr hx).trans ?_
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith only [Real.add_one_le_exp (8:ℝ)])
  refine (piece_mean hξ (by exact neg_nonpos.mpr (by positivity)) hb hl.le h₀ h₁ htail).trans ?_
  have he' := ENNReal.ofReal_le_ofReal (show Real.exp (ξ * (-(d^3*A)+B)) +
      L * momentConstant M ≤ 1/4 by linarith)
  rw [ENNReal.ofReal_div_of_pos (by norm_num)] at he'
  norm_num at he' ⊢
  exact he'

/-- Choose a fixed relative tube width D and tilt θ so that the mean
of every crossing factor is at most 1/4. They are independent of the
price, height, tolerance, center and sign. -/
theorem exists_tilt (hμ : ConditionB μ) (hp₀ : (∫ t, t ∂μ) < p₀) (hI : p₀ ≤ p₁)
    (R : ℝ) :
    ∃ D θ : ℝ, R < D ∧ 0 < θ ∧
      ∀ p ∈ Icc p₀ p₁, ∀ {m : ℤ} (hm : 0 < m) {A : ℝ}, costScale μ p hm ≤ A →
      ∃ hξ : 0 ≤ θ / A,
      (∀ γ σ : ℝ, |σ| = 1 →
        (pieceFactors (crossings m (outerSlope μ p hm) γ D (widthAt μ p hm A) R σ)
          p (price μ p) (θ/A) (splitBound μ p₀ p₁) hξ).mean μ ≤ 1/4) ∧
      (∀ γ : ℝ, (pieceFactors (pieces (tube m (outerSlope μ p hm) γ D (widthAt μ p hm A)))
          p (price μ p) (θ/A) 0 hξ).optional.mean μ ≤ ENNReal.ofReal restBound) := by
  obtain ⟨c,hc,ht⟩ := tube_maximum hμ hp₀ hI
  let B := splitBound μ p₀ p₁
  let M := (c/8/weightSpread μ) * B
  let L := (1/8) / momentConstant M
  have hB : 0 < B := splitBound_pos ..
  have hδ := weightSpread_pos hμ
  have hmc := momentConstant_pos M
  have hL : 0 < L := by unfold L; positivity
  have hε : 0 < min L (L^2/(2*Real.exp 4)) := by positivity
  have hev : ∀ᶠ d : ℝ in atTop, R < d^4 :=
    (tendsto_pow_atTop (by norm_num : (4:ℕ) ≠ 0)).eventually (eventually_gt_atTop R)
  obtain ⟨d,hD,hd,hd',hp⟩ := (hev.and ((eventually_ge_atTop (1 : ℝ)).and
    ((eventually_ge_atTop ((M+8)/(c/8))).and (wide_limit hμ hp₀ hI R hε)))).exists
  have hd0 := zero_lt_one.trans_le hd
  have hd4 : 1 ≤ d^4 := one_le_pow₀ hd
  refine ⟨d^4,c/8/d^2,hD,by positivity,?_⟩
  intro p hI' m hm A hA
  have ha := (costScale_pos hμ (hp₀.trans_le hI'.1) hm).trans_le hA
  have hξ : 0 < c/8/d^2/A := by positivity
  have hδ' := (costScale_lower hμ (hp₀.trans_le hI'.1) hm).2.trans hA
  have hb : (c/8/d^2/A)*B ≤ M := by
    refine mul_le_mul_of_nonneg_right ?_ hB.le
    rw [div_div (c/8) (d^2) A]
    exact div_le_div_of_nonneg_left (by positivity) hδ
      (hδ'.trans (le_mul_of_one_le_left ha.le (one_le_pow₀ hd)))
  have hlo : (c/8/d^2/A) * (d^3*A) ≥ M + 8 := by
    have he : c/8/d^2/A * (d^3*A) = d * (c/8) := by field_simp
    rw [he]
    exact (div_le_iff₀ (by positivity)).mp hd'
  refine ⟨hξ.le,?_,?_⟩
  · intro γ σ hσ
    refine crossing_mean hξ ha hd hb hlo hL (div_mul_cancel₀ _ hmc.ne').le
      (hp p hI' hm hA γ σ hσ) ?_
    refine high_levels hc hd ha (D := 3*d^4) le_rfl ?_
    intro z hz
    refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
      (ht p hI' hm hA γ (3*d^4) z (by linarith only [hd4]) hz)
    rintro ω ⟨b,hw,hv⟩
    exact ⟨b,hw.1,hv⟩
  · intro γ
    exact remainder_mean hξ (high_levels hc hd ha (D := d^4)
      (by linarith only [hd4]) (ht p hI' hm hA γ (d^4) · hd4))

end LPP.Tube
