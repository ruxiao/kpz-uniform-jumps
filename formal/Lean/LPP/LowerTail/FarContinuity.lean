module

public import LPP.LowerTail.FarFree
public import LPP.Shape.Contacts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dependence of the free score on the label

Proved. For `p ≥ p₀` choose one smaller admissible label `r`. The free
score at `r`, less its vertical lower bound, controls the displacement of
every maximizer at `p`. Its expectation is at most `price μ r * m`.
This gives the continuity of `d_m` on p. 36 with a Lipschitz bound of
order `m` on each half-line of labels bounded away from the mean.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped NNReal

namespace LPP.LowerTail
open Shape

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {r p₀ p s : ℝ} {m : ℤ}

private theorem freeScore_sub_le (hμ : ConditionB μ) (hr : (∫ x, x ∂μ) < r)
    (hr₀ : r < p₀) (hp : p₀ ≤ p) (hs : p₀ ≤ s) (hm : 0 < m) :
    ∀ᵐ ω ∂iid μ,
      freeScore p (price μ p) hm ω - freeScore s (price μ s) hm ω ≤
        |p - s| * ((freeScore r (price μ r) hm ω + price μ r * m) / (p₀ - r))
          + |price μ p - price μ s| * m := by
  have hp₀ := hr.trans hr₀
  filter_upwards [hμ.ae_weights, freeScore_attained hμ (hp₀.trans_le hp) hm,
    (freeScore_spec hμ hr hm).1, (freeScore_spec hμ (hp₀.trans_le hs) hm).1]
    with ω hw hj hR hS
  obtain ⟨j, hj⟩ := hj
  have hlo := vertical_le_freeScore (fun v ↦ (hw v).1) p (price μ p) hm
  have hcomp (a : ℝ) (ha : freeValue ω a (price μ a) hm = ↑(freeScore a (price μ a) hm ω)) :
      freeScore p (price μ p) hm ω - freeScore a (price μ a) hm ω ≤
        (a - p) * j + (price μ a - price μ p) * m := by
    have hu := (free_le_iff ha _).mp le_rfl j
    rw [hj]
    simp [endpointValue, rowValue] at hu ⊢
    linarith only [hu]
  have hbound : (j : ℝ) ≤ (freeScore r (price μ r) hm ω + price μ r * m) / (p₀ - r) := by
    rw [le_div_iff₀ (sub_pos.mpr hr₀)]
    linarith only [hlo, hcomp r hR, mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg (α := ℝ) j)]
  refine (hcomp s hS).trans (add_le_add ?_ ?_)
  · exact mul_le_mul (by rw [abs_sub_comm]; exact le_abs_self _) hbound
      (Nat.cast_nonneg _) (abs_nonneg _)
  · exact mul_le_mul_of_nonneg_right (by rw [abs_sub_comm]; exact le_abs_self _)
      (Int.cast_nonneg hm.le)

theorem freeScore_L1_change (hμ : ConditionB μ) (hr : (∫ x, x ∂μ) < r)
    (hr₀ : r < p₀) (hp : p₀ ≤ p) (hs : p₀ ≤ s) (hm : 0 < m) :
    (∫ ω, |freeScore p (price μ p) hm ω - freeScore s (price μ s) hm ω| ∂iid μ) ≤
      |p - s| * (price μ r * m / (p₀ - r)) + |price μ p - price μ s| * m := by
  have hp₀ := hr.trans hr₀
  have hP := (freeScore_spec hμ (hp₀.trans_le hp) hm).2.1
  have hS := (freeScore_spec hμ (hp₀.trans_le hs) hm).2.1
  obtain ⟨-, hR, hmean, -⟩ := freeScore_spec hμ hr hm
  have hI : Integrable
      (fun ω ↦ freeScore r (price μ r) hm ω + price μ r * m) (iid μ) :=
    hR.add (integrable_const _)
  calc
    _ ≤ ∫ ω, |p - s| * ((freeScore r (price μ r) hm ω + price μ r * m) / (p₀ - r))
          + |price μ p - price μ s| * m ∂iid μ := by
      refine integral_mono_ae (hP.sub hS).abs
        (((hI.div_const _).const_mul _).add (integrable_const _)) ?_
      filter_upwards [freeScore_sub_le hμ hr hr₀ hp hs hm, freeScore_sub_le hμ hr hr₀ hs hp hm]
        with ω ha hb
      rw [abs_sub_comm s p, abs_sub_comm (price μ s) (price μ p)] at hb
      exact abs_le.mpr ⟨by linarith only [hb], ha⟩
    _ ≤ _ := by
      rw [integral_add ((hI.div_const _).const_mul _) (integrable_const _), integral_const_mul,
        integral_div, integral_add hR (integrable_const _)]
      simp only [integral_const, probReal_univ, one_smul]
      exact add_le_add (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (add_le_of_nonpos_left hmean) (sub_pos.mpr hr₀).le)
          (abs_nonneg _)) le_rfl

theorem freeAbsMean_lipschitz_Ici (hμ : ConditionB μ) (hp₀ : (∫ x, x ∂μ) < p₀) :
    ∃ K : ℝ≥0, ∀ {m : ℤ} (hm : 0 < m),
      LipschitzOnWith (K * m.toNat) (fun p ↦ freeAbsMean μ p hm) (Ici p₀) := by
  obtain ⟨r, hr, hr₀⟩ := exists_between hp₀
  obtain ⟨L, hL⟩ := price_lipschitz_Ici hμ hp₀
  have hK := div_nonneg (nonneg_price hμ hr) (sub_pos.mpr hr₀).le
  let K : ℝ≥0 := ⟨price μ r / (p₀ - r) + L, add_nonneg hK L.coe_nonneg⟩
  refine ⟨K, ?_⟩
  intro m hm
  refine LipschitzOnWith.of_dist_le_mul fun p hp s hs ↦ ?_
  have hP := (freeScore_spec hμ (hp₀.trans_le hp) hm).2.1
  have hS := (freeScore_spec hμ (hp₀.trans_le hs) hm).2.1
  have hq := hL.dist_le_mul p hp s hs
  rw [Real.dist_eq, Real.dist_eq] at hq
  rw [Real.dist_eq, Real.dist_eq, freeAbsMean, freeAbsMean, absMean, absMean,
    ← integral_sub hP.abs hS.abs]
  refine abs_integral_le_integral_abs.trans ((integral_mono (hP.abs.sub hS.abs).abs
    (hP.sub hS).abs (fun _ ↦ abs_abs_sub_abs_le _ _)).trans
      ((freeScore_L1_change hμ hr hr₀ hp hs hm).trans ?_))
  rw [NNReal.coe_mul, NNReal.coe_natCast, ← Int.cast_natCast, Int.toNat_of_nonneg hm.le]
  change _ ≤ (price μ r / (p₀ - r) + L) * (m : ℝ) * |p - s|
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right hq (Int.cast_nonneg hm.le))).trans_eq ?_
  ring

theorem continuousOn_freeAbsMean (hμ : ConditionB μ) (hm : 0 < m) :
    ContinuousOn (fun p ↦ freeAbsMean μ p hm) (Ioi (∫ x, x ∂μ)) := by
  intro p hp
  obtain ⟨p₀, hp₀, h⟩ := exists_between (show (∫ x, x ∂μ) < p from hp)
  obtain ⟨_, hK⟩ := freeAbsMean_lipschitz_Ici hμ hp₀
  exact ((hK hm).continuousOn.continuousAt (Ici_mem_nhds h)).continuousWithinAt

end LPP.LowerTail
