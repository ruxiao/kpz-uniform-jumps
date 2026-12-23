module

public import LPP.Directional.SeparatedBK
public import LPP.Directional.Envelope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Free maxima from separated starts, p. 49

For two starts separated by at least L widths, a common terminal requires
at least one translated optimum to lie more than L/4 widths from its
reference column. The exponential displacement tail gives the required
uniform error of order 1/L.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace LPP.Directional
open LowerTail Shape Stationary

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {ν : ProbabilityMeasure State}
  {p p₀ p₁ c C L : ℝ} {m i k : ℤ} {hm : 0 < m}

private theorem exponential_inv_bound (hc : 0 < c) (hL : 0 < L) :
    Real.exp (-c * (L/4)) ≤ (4/c)/L := by
  rw [neg_mul, Real.exp_neg, ← one_div]
  have h : c * (L/4) ≤ Real.exp (c * (L/4)) :=
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  exact (one_div_le_one_div_of_le (by positivity) h).trans_eq
    (by field_simp)

private theorem terminal_collision_le
    (hc : 0 < c) (hC : 0 < C) (hw : 0 < width μ p hm)
    (ht : ∀ z : ℝ, 0 ≤ z →
      (iid μ).real {ω | z <
        |(freeTerminal p (price μ p) hm ω:ℝ) - firstMin μ p hm| / width μ p hm} ≤
        C * Real.exp (-c*z))
    (hL : 1 ≤ L) (hs : L * width μ p hm ≤ (k:ℝ) - i) :
    (iid μ).real {ω | shiftedTerminal p (price μ p) hm i ω =
        shiftedTerminal p (price μ p) hm k ω} ≤ (8*C/c)/L := by
  let J := freeTerminal p (price μ p) hm
  let j := firstMin μ p hm
  let w := width μ p hm
  let D := {ω | L/4 < |(J ω:ℝ) - j| / w}
  let E (i : ℤ) := translate (i,0) ⁻¹' D
  have hL' : 0 < L := zero_lt_one.trans_le hL
  have hw' : 0 < (w:ℝ) := by exact_mod_cast hw
  have ha (r : ℤ) : (iid μ).real (E r) ≤ C * ((4/c)/L) := by
    have hmJ : Measurable fun ω => (J ω:ℝ) :=
      (measurable_of_countable fun n : ℕ => (n:ℝ)).comp (measurable_freeTerminal ..)
    have hD : MeasurableSet D := measurableSet_lt measurable_const
      (by simpa only [Real.norm_eq_abs, Pi.sub_apply] using
        ((hmJ.sub (measurable_const (a := (j:ℝ)))).norm.div_const (w:ℝ)))
    unfold E
    rw [(iid_translate μ (r,0)).measureReal_preimage hD.nullMeasurableSet]
    exact (ht (L/4) (by positivity)).trans
      (mul_le_mul_of_nonneg_left (exponential_inv_bound hc hL') hC.le)
  refine le_trans (measureReal_mono (s₂ := E i ∪ E k) ?_) ?_
  · intro ω hω
    have he : (i:ℝ) + (J (translate (i,0) ω):ℝ) = (k:ℝ) + (J (translate (k,0) ω):ℝ) := by
      change i + (J (translate (i,0) ω):ℤ) = k + (J (translate (k,0) ω):ℤ) at hω
      exact_mod_cast hω
    change L/4 < |(J (translate (i,0) ω):ℝ) - j| / w ∨
      L/4 < |(J (translate (k,0) ω):ℝ) - j| / w
    by_contra! hn
    have hu := (abs_le.mp ((div_le_iff₀ hw').mp hn.1)).2
    have hl := (abs_le.mp ((div_le_iff₀ hw').mp hn.2)).1
    change L * w ≤ (k:ℝ) - i at hs
    linarith only [he,hu,hl,hs,mul_pos hL' hw']
  · refine (measureReal_union_le _ _).trans ((add_le_add (ha i) (ha k)).trans_eq ?_)
    ring

/-- Uniform joint exceedance estimate for any two separated starting columns. -/
theorem uniform_shiftedScore_pair (hμ : ConditionB μ) (hp₀ : (∫ x, x ∂μ) < p₀)
    (hI : p₀ ≤ p₁) :
    ∃ D : ℝ, 0 < D ∧ ∀ p ∈ Icc p₀ p₁, ∀ {m : ℤ} (hm : 0 < m),
      ∀ {L : ℝ}, 1 ≤ L → ∀ {i k : ℤ}, L * width μ p hm ≤ (k:ℝ) - i → ∀ t : ℝ,
        (iid μ).real {ω | t < shiftedScore p (price μ p) hm i ω ∧
          t < shiftedScore p (price μ p) hm k ω} ≤
          ((iid μ).real {ω | t < freeScore p (price μ p) hm ω})^2 + D/L := by
  obtain ⟨c,C,hc,hC,ht⟩ := uniform_freeTerminal_tail hμ hp₀ hI
  refine ⟨8*C/c, by positivity, ?_⟩
  intro p hp m hm L hL i k hs t
  have hp' := hp₀.trans_le hp.1
  have hw : 0 < width μ p hm := widthAt_pos hμ hp' (hm := hm) le_rfl
  exact (shiftedScore_pair_le hμ hp' hm i k t).trans
    (add_le_add le_rfl (terminal_collision_le hc hC hw (ht p hp hm) hL hs))

/-- Version on any recovering law with the prescribed weight marginal. The
same constant works for every such law and every threshold. -/
theorem uniform_optScore_pair (hμ : ConditionB μ) (hp₀ : (∫ x, x ∂μ) < p₀)
    (hI : p₀ ≤ p₁) :
    ∃ D : ℝ, 0 < D ∧ ∀ {ν : ProbabilityMeasure State}, RecoveringLaw (iidLaw μ) ν →
      ∀ p ∈ Icc p₀ p₁, ∀ {m : ℤ} (hm : 0 < m), ∀ {L : ℝ}, 1 ≤ L →
        ∀ {l : ℤ}, L * width μ p hm ≤ (l:ℝ) → ∀ t : ℝ,
        (ν : Measure State).real {s | t < optScore p (price μ p) hm 0 s ∧
          t < optScore p (price μ p) hm l s} ≤
          ((ν : Measure State).real {s | t < optScore p (price μ p) hm 0 s})^2 + D/L := by
  obtain ⟨D,hD,h⟩ := uniform_shiftedScore_pair hμ hp₀ hI
  refine ⟨D,hD,?_⟩
  intro ν hν p hp m hm L hL l hl t
  let E (i : ℤ) := {ω | t < shiftedScore p (price μ p) hm i ω}
  have he (i : ℤ) : MeasurableSet (E i) :=
    measurableSet_lt measurable_const ((measurable_freeScore ..).comp
      (iid_translate μ (i,0)).measurable)
  have hw := hν.weights_preserving (μ := μ) rfl
  change (ν : Measure State).real (weights ⁻¹' (E 0 ∩ E l)) ≤
    ((ν : Measure State).real (weights ⁻¹' E 0))^2 + D/L
  rw [hw.measureReal_preimage ((he 0).inter (he l)).nullMeasurableSet,
    hw.measureReal_preimage (he 0).nullMeasurableSet]
  have he₀ : (iid μ).real (E 0) = (iid μ).real {ω | t < freeScore p (price μ p) hm ω} :=
    shiftedScore_law μ _ _ hm 0 t
  rw [he₀]
  exact h p hp hm hL (i := 0) (k := l) (by simpa using hl) t

end LPP.Directional
