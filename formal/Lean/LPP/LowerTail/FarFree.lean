module

public import LPP.LowerTail.Far
public import LPP.LowerTail.FreeScore
import LPP.Paths.Influence
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Truncating a free terminal, p. 36

Proved. A maximizing endpoint can never have lower score than the vertical
path. The summed long-displacement bound thus controls all maximizers, even
in the presence of ties. The same comparison bounds the excess of the free
score over a finite window. Integration gives a uniform exponential error
in the first absolute moment.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real
open scoped ENNReal

namespace LPP.LowerTail
open Shape

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p₀ p q C c z : ℝ} {m : ℤ} {N : ℕ}

theorem vertical_le_window {ω : Site → ℝ} (hω : ∀ v, 0 ≤ ω v) (p q : ℝ) (hm : 0 < m)
    (N : ℕ) : -(q * m) ≤ windowValue ω p q hm N := by
  refine le_trans ?_ (endpoint_le_window ω p q hm (Nat.zero_le N))
  have h : (0 : Site) ≤ (0, m - 1) := ⟨le_rfl, by change 0 ≤ m - 1; omega⟩
  have hv := add_nonneg (passage_nonneg hω h) (hω (0, m - 1))
  simpa [endpointValue, rowValue] using sub_le_sub hv (le_refl (q * m))

theorem vertical_le_freeScore {ω : Site → ℝ} (hω : ∀ v, 0 ≤ ω v) (p q : ℝ) (hm : 0 < m) :
    -(q * m) ≤ freeScore p q hm ω :=
  (vertical_le_window hω p q hm 0).trans (le_add_of_nonneg_left ENNReal.toReal_nonneg)

/-- The nonpositive mean and the vertical lower bound give a linear bound
on `d_m` for every label above `p₀`. -/
theorem freeAbsMean_le (hμ : ConditionB μ) (hp₀ : (∫ x, x ∂μ) < p₀) (hp : p₀ ≤ p)
    (hm : 0 < m) : freeAbsMean μ p hm ≤ 2 * price μ p₀ * m := by
  obtain ⟨-, hi, hmean, -⟩ := freeScore_spec hμ (hp₀.trans_le hp) hm
  have hq := price_antitone hμ hp₀ (hp₀.trans_le hp) hp
  have hm' : (0 : ℝ) ≤ m := Int.cast_nonneg hm.le
  have hb := mul_le_mul_of_nonneg_right hq hm'
  have hc := mul_nonneg (nonneg_price hμ hp₀) hm'
  have h : freeAbsMean μ p hm ≤
      ∫ ω, freeScore p (price μ p) hm ω + 2 * price μ p₀ * m ∂iid μ := by
    refine integral_mono_ae hi.abs (hi.add (integrable_const _)) ?_
    filter_upwards [hμ.ae_weights] with ω hω
    have hv := vertical_le_freeScore (fun v ↦ (hω v).1) p (price μ p) hm
    change |freeScore p (price μ p) hm ω| ≤ freeScore p (price μ p) hm ω + _
    rw [abs_le]
    constructor <;> linarith only [hv, hb, hc]
  rw [integral_add hi (integrable_const _), integral_const, probReal_univ, one_smul] at h
  exact h.trans (add_le_of_nonpos_left hmean)

private theorem free_window_bound (ω : Site → ℝ) (p q : ℝ) (hm : 0 < m)
    (h : ∀ j : ℕ, endpointValue ω p q hm (Int.natCast_nonneg j) ≤ windowValue ω p q hm N + z) :
    |freeScore p q hm ω - windowValue ω p q hm N| ≤ z := by
  have hg : gain p q hm ω ≤
      ENNReal.ofReal (windowValue ω p q hm N + z - windowValue ω p q hm 0) := by
    refine iSup_le fun n ↦ ENNReal.ofReal_le_ofReal (sub_le_sub ?_ le_rfl)
    obtain ⟨j, -, hj⟩ := window_attained ω p q hm n
    exact hj.trans_le (h j)
  have he := freeScore_eq (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hg)
  have hu := (free_le_iff he _).mpr h
  obtain ⟨i, -, hi⟩ := window_attained ω p q hm N
  have hl := hi.trans_le ((free_le_iff he _).mp le_rfl i)
  rw [abs_of_nonneg (sub_nonneg.mpr hl)]
  linarith only [hu]

namespace FarBound

variable (h : FarBound μ p₀ C c) (hμ : ConditionB μ)

include h hμ

/-- A single event controls all maximizing displacements, simultaneously
in the label and vertical penalty. -/
theorem maximizer_tail (hm : 0 < m) (hfar : C * m ≤ N) :
    (iid μ).real {ω | ∃ (p : ℝ), p₀ ≤ p ∧ ∃ (q : ℝ) (j : ℕ), N ≤ j ∧
      freeScore p q hm ω = endpointValue ω p q hm (Int.natCast_nonneg j)} ≤
      tailFactor c * exp (-(2 * c ^ 2) * ((N : ℝ) + m)) := by
  have hs := h.summed_tail hμ hm hfar (le_refl (0 : ℝ))
  simp only [add_zero] at hs
  refine le_trans ?_ hs
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [hμ.ae_weights] with ω hω
  rintro ⟨p, hp, q, j, hj, he⟩
  refine ⟨j, hj, ?_⟩
  have h₁ := vertical_le_freeScore (fun v ↦ (hω v).1) p q hm
  rw [he] at h₁
  have h₂ := endpoint_le_no_penalty ω hp q hm (Int.natCast_nonneg j)
  have hn := mul_nonneg h.margin_pos.le
    (add_nonneg (Nat.cast_nonneg (α := ℝ) j) (Int.cast_nonneg hm.le))
  linarith only [h₁, h₂, hn]

/-- Uniform upper tail for the absolute truncation error, including at zero. -/
theorem truncation_tail (hm : 0 < m) (hfar : C * m ≤ N) (hz : 0 ≤ z) :
    (iid μ).real {ω | ∃ p ≥ p₀, ∃ q : ℝ, z < |freeScore p q hm ω - windowValue ω p q hm N|} ≤
      tailFactor c * exp (-(2 * c ^ 2) * ((N : ℝ) + m + z)) := by
  refine le_trans ?_ (h.summed_tail hμ hm hfar hz)
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [hμ.ae_weights] with ω hω
  rintro ⟨p, hp, q, he⟩
  by_contra hnot
  apply he.not_ge
  refine free_window_bound ω p q hm fun j ↦ ?_
  rcases le_total j N with hj | hj
  · exact (endpoint_le_window ω p q hm hj).trans (le_add_of_nonneg_right hz)
  have ht : endpointValue ω p₀ 0 hm (Int.natCast_nonneg j) < -c * ((j : ℝ) + m) + z :=
    lt_of_not_ge fun ht ↦ hnot ⟨j, hj, ht⟩
  have h₁ := vertical_le_window (fun v ↦ (hω v).1) p q hm N
  have h₂ := endpoint_le_no_penalty ω hp q hm (Int.natCast_nonneg j)
  have hn := mul_nonneg h.margin_pos.le
    (add_nonneg (Nat.cast_nonneg (α := ℝ) j) (Int.cast_nonneg hm.le))
  linarith only [h₁, h₂, ht, hn]

/-- Exponentially small error in the first absolute moment, uniformly
in the label above the cutoff. -/
theorem truncation_L1 (hp : p₀ ≤ p) (hm : 0 < m) (hfar : C * m ≤ N) :
    (∫ ω, |freeScore p (price μ p) hm ω - windowValue ω p (price μ p) hm N| ∂iid μ) ≤
      tailFactor c * exp (-(2 * c ^ 2) * ((N : ℝ) + m)) / (2 * c ^ 2) := by
  let a := 2 * c ^ 2
  let b := tailFactor c * exp (-a * ((N : ℝ) + m))
  have ha : 0 < a := mul_pos (by norm_num) (sq_pos_of_pos h.margin_pos)
  have hi : Integrable
      (fun ω ↦ |freeScore p (price μ p) hm ω - windowValue ω p (price μ p) hm N|) (iid μ) :=
    (((freeScore_spec hμ (h.label.trans_le hp) hm).2.1).sub
      (integrable_window hμ p (price μ p) hm N)).abs
  rw [hi.integral_eq_integral_meas_lt (ae_of_all _ fun _ ↦ abs_nonneg _)]
  calc
    _ ≤ ∫ z in Ioi (0 : ℝ), b * exp (-a * z) := by
      refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ measureReal_nonneg)
        ((integrableOn_exp_mul_Ioi (neg_neg_of_pos ha) 0).const_mul _) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
      have hs := h.truncation_tail hμ hm hfar (le_of_lt (show 0 < z from hz))
      refine (measureReal_mono ?_).trans (hs.trans_eq ?_)
      · intro ω hω
        exact ⟨p, hp, price μ p, hω⟩
      · change tailFactor c * exp (-a * ((N : ℝ) + m + z)) = b * exp (-a * z)
        unfold b
        rw [mul_add, exp_add, mul_assoc]
    _ = b / a := by
      rw [integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos ha), mul_zero, exp_zero]
      ring


/-- Difference of the first absolute moments when the terminal is
restricted to the first `N + 1` columns. -/
theorem truncation_absMean (hp : p₀ ≤ p) (hm : 0 < m) (hfar : C * m ≤ N) :
    |freeAbsMean μ p hm - absMean (iid μ) (fun ω ↦ windowValue ω p (price μ p) hm N)| ≤
      tailFactor c * exp (-(2 * c ^ 2) * ((N : ℝ) + m)) / (2 * c ^ 2) := by
  have hU := (freeScore_spec hμ (h.label.trans_le hp) hm).2.1
  have hW := integrable_window hμ p (price μ p) hm N
  rw [freeAbsMean, absMean, absMean, ← integral_sub hU.abs hW.abs]
  exact abs_integral_le_integral_abs.trans ((integral_mono (hU.abs.sub hW.abs).abs
    (hU.sub hW).abs (fun _ ↦ abs_abs_sub_abs_le _ _)).trans (h.truncation_L1 hμ hp hm hfar))

end FarBound
end LPP.LowerTail
