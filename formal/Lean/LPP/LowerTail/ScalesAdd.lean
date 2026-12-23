module

public import LPP.LowerTail.Scales
import Mathlib.Tactic.Linarith

/-!
# Concatenation and comparison at multiples of a height

Proved. These are the three bounds in (3.10), pp. 38–39. For fixed endpoints
we concatenate the two prescribed displacements. For the free score we
first integrate over the independent upper slab after fixing a maximizing
terminal in the lower slab. Subadditivity of the expected negative part
keeps the factor two independent of the number of slabs.
-/

@[expose] public section
noncomputable section

open MeasureTheory

namespace LPP.LowerTail
open Shape

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : ℝ} {m l : ℤ}

/-- The expected negative part of the free maximum. -/
def freeLoss (μ : Measure ℝ) [IsProbabilityMeasure μ] (p : ℝ) (hm : 0 < m) : ℝ :=
  ∫ ω, (freeScore p (price μ p) hm ω)⁻ ∂iid μ

private theorem loss_add (x y : ℝ) : (x + y)⁻ ≤ x⁻ + y⁻ := by
  rw [negPart_def, neg_add, sup_le_iff]
  exact ⟨add_le_add le_sup_left le_sup_left, add_nonneg (negPart_nonneg x) (negPart_nonneg y)⟩

private theorem measurable_loss (p q : ℝ) (hm : 0 < m) :
    Measurable (fun ω ↦ (freeScore p q hm ω)⁻) :=
  (measurable_freeScore p q hm).neg.sup_const 0

variable (hμ : ConditionB μ)

include hμ

theorem endpointCost_add (p : ℝ) (hm : 0 < m) (hl : 0 < l) (i j : ℕ) :
    endpointCost μ p (add_pos hm hl) (i + j) ≤
      endpointCost μ p hm i + endpointCost μ p hl j := by
  let q := price μ p
  let Y (ω : Site → ℝ) := endpointValue ω p q hl (Int.natCast_nonneg j)
  have hY : Measurable Y := measurable_rowValue_of_rows (W := id) p q _
    (fun v _ _ ↦ measurable_pi_apply v)
  have ht := iid_translate μ (i, m)
  have hi := (ht.integrable_comp hY.aestronglyMeasurable).mpr
    (integrable_endpoint hμ p q hl (Int.natCast_nonneg j))
  have he := integral_map_of_stronglyMeasurable ht.measurable (μ := iid μ) hY.stronglyMeasurable
  rw [ht.map_eq] at he
  have h₁ := integrable_endpoint hμ p q hm (Int.natCast_nonneg i)
  have h₂ := integrable_endpoint hμ p q (add_pos hm hl) (Int.natCast_nonneg (i + j))
  have h := integral_mono (h₁.add hi) h₂ fun ω ↦ by
    have hjoin : joinRows m (ω, ω) = ω := by funext v; simp [joinRows]
    have hc := endpoint_joinRows ω ω p q hm hl i j
    rw [hjoin] at hc
    exact hc
  rw [integral_add' h₁ hi] at h
  unfold endpointCost cost
  rw [← neg_add]
  apply neg_le_neg
  refine le_trans (add_le_add le_rfl he.le) h

variable (hp : (∫ x, x ∂μ) < p)

include hp

theorem minCost_add (hm : 0 < m) (hl : 0 < l) :
    minCost μ p (add_pos hm hl) ≤ minCost μ p hm + minCost μ p hl := by
  have h := endpointCost_add hμ p hm hl (firstMin μ p hm) (firstMin μ p hl)
  rw [firstMin_spec hμ hp, firstMin_spec hμ hp] at h
  exact (minCost_le hμ hp _ _).trans h

theorem integrable_loss (hm : 0 < m) :
    Integrable (fun ω ↦ (freeScore p (price μ p) hm ω)⁻) (iid μ) :=
  ((freeScore_spec hμ hp hm).2.1.neg).sup (integrable_const _)

theorem freeLoss_le (hm : 0 < m) : freeLoss μ p hm ≤ freeAbsMean μ p hm := by
  refine integral_mono (integrable_loss hμ hp hm) (freeScore_spec hμ hp hm).2.1.abs fun ω ↦ ?_
  exact sup_le (neg_le_abs _) (abs_nonneg _)

theorem freeAbsMean_le_loss (hm : 0 < m) : freeAbsMean μ p hm ≤ 2 * freeLoss μ p hm := by
  obtain ⟨-, hi, he, -⟩ := freeScore_spec hμ hp hm
  rw [freeAbsMean, absMean, integral_abs_eq_two_mul_integral_negPart_add_integral hi]
  exact add_le_of_nonpos_right he

theorem freeLoss_add (hm : 0 < m) (hl : 0 < l) :
    freeLoss μ p (add_pos hm hl) ≤ freeLoss μ p hm + freeLoss μ p hl := by
  let q := price μ p
  let F (z : (Site → ℝ) × (Site → ℝ)) := (freeScore p q (add_pos hm hl) (joinRows m z))⁻
  have hj := joinRows_preserving μ m
  have hi : Integrable F ((iid μ).prod (iid μ)) :=
    (hj.integrable_comp (measurable_loss p q (add_pos hm hl)).aestronglyMeasurable).mpr
      (integrable_loss hμ hp _)
  have he : freeLoss μ p (add_pos hm hl) = ∫ ω, ∫ η, F (ω, η) ∂iid μ ∂iid μ := by
    rw [← integral_prod F hi]
    have h := integral_map_of_stronglyMeasurable hj.measurable
      (μ := (iid μ).prod (iid μ)) (measurable_loss p q (add_pos hm hl)).stronglyMeasurable
    rw [hj.map_eq] at h
    exact h
  have hfull := hj.quasiMeasurePreserving.ae (freeScore_spec hμ hp (add_pos hm hl)).1
  rw [he]
  calc
    _ ≤ ∫ ω, (freeScore p q hm ω)⁻ + freeLoss μ p hl ∂iid μ := by
      refine integral_mono_ae hi.integral_prod_left
        ((integrable_loss hμ hp hm).add (integrable_const _)) ?_
      filter_upwards [hi.prod_right_ae, Measure.ae_ae_of_ae_prod hfull,
        freeScore_attained hμ hp hm] with ω hω hf ha
      obtain ⟨i, hei⟩ := ha
      let Y (η : Site → ℝ) := (freeScore p q hl (translate (i,m) η))⁻
      have ht := iid_translate μ (i, m)
      have hy : Integrable Y (iid μ) :=
        (ht.integrable_comp (measurable_loss p q hl).aestronglyMeasurable).mpr
          (integrable_loss hμ hp hl)
      have hey : freeLoss μ p hl = ∫ η, Y η ∂iid μ := by
        have hy' := integral_map_of_stronglyMeasurable ht.measurable (μ := iid μ)
          (measurable_loss p q hl).stronglyMeasurable
        rw [ht.map_eq] at hy'
        exact hy'
      change (∫ η, F (ω, η) ∂iid μ) ≤ (freeScore p q hm ω)⁻ + freeLoss μ p hl
      calc
        _ ≤ ∫ η, (freeScore p q hm ω)⁻ + Y η ∂iid μ := by
          refine integral_mono_ae hω ((integrable_const _).add hy) ?_
          filter_upwards [hf, ht.quasiMeasurePreserving.ae (freeScore_attained hμ hp hl)]
            with η hη hj'
          obtain ⟨j, hej⟩ := hj'
          have hu := (free_le_iff hη _).mp le_rfl (i + j)
          have hb := (endpoint_joinRows ω η p q hm hl i j).trans hu
          rw [← hei, ← hej] at hb
          exact (negPart_anti hb).trans (loss_add _ _)
        _ = _ := by
          rw [integral_add (integrable_const _) hy, integral_const, probReal_univ,
            one_smul, hey]
    _ = _ := by
      rw [integral_add (integrable_loss hμ hp hm) (integrable_const _), integral_const,
        probReal_univ, one_smul]
      rfl

theorem freeAbsMean_add (hm : 0 < m) (hl : 0 < l) :
    freeAbsMean μ p (add_pos hm hl) ≤ 2 * (freeAbsMean μ p hm + freeAbsMean μ p hl) := by
  have h := (freeLoss_add hμ hp hm hl).trans
    (add_le_add (freeLoss_le hμ hp hm) (freeLoss_le hμ hp hl))
  exact (freeAbsMean_le_loss hμ hp _).trans (mul_le_mul_of_nonneg_left h (by norm_num))

theorem minCost_mul (hm : 0 < m) {n : ℕ} (hn : 0 < n) :
    minCost μ p (mul_pos (Int.natCast_pos.mpr hn) hm) ≤ n * minCost μ p hm := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have h := (minCost_add hμ hp (mul_pos (Int.natCast_pos.mpr hn) hm) hm).trans
      (add_le_add ih le_rfl)
    simpa only [Nat.cast_succ, add_mul, one_mul] using h

theorem freeLoss_mul (hm : 0 < m) {n : ℕ} (hn : 0 < n) :
    freeLoss μ p (mul_pos (Int.natCast_pos.mpr hn) hm) ≤ n * freeLoss μ p hm := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have h := (freeLoss_add hμ hp (mul_pos (Int.natCast_pos.mpr hn) hm) hm).trans
      (add_le_add ih le_rfl)
    simpa only [Nat.cast_succ, add_mul, one_mul] using h

theorem freeAbsMean_mul (hm : 0 < m) {n : ℕ} (hn : 0 < n) :
    freeAbsMean μ p (mul_pos (Int.natCast_pos.mpr hn) hm) ≤ 2 * n * freeAbsMean μ p hm := by
  rw [mul_assoc]
  have h := (freeLoss_mul hμ hp hm hn).trans
    (mul_le_mul_of_nonneg_left (freeLoss_le hμ hp hm) (Nat.cast_nonneg n))
  exact (freeAbsMean_le_loss hμ hp _).trans (mul_le_mul_of_nonneg_left h (by norm_num))

theorem costScale_mul (hm : 0 < m) {n : ℕ} (hn : 0 < n) :
    costScale μ p (mul_pos (Int.natCast_pos.mpr hn) hm) ≤ 2 * n * costScale μ p hm := by
  unfold costScale
  linarith only [freeAbsMean_mul hμ hp hm hn, minCost_mul hμ hp hm hn,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (minCost_nonneg hμ hp hm)]

end LPP.LowerTail
