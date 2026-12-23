module

public import LPP.Tube.Drop
public import LPP.Tube.Quantile
public import LPP.Tube.SplitContinuity
public import LPP.Tube.SplitPrice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # An exponential tail for the maximum score in a tube (3.19), pp. 45–46

The rate is uniform on the full compact interval of prices, for all positive
heights and all tolerances above the cost scale.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace LPP.Tube
open LowerTail Shape

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p₀ p₁ : ℝ}

/-- Equation (3.19). In the event on the left, both endpoints of each
candidate piece are free and every visited vertex must be in the tube. -/
theorem tube_maximum (hμ : ConditionB μ) (hp₀ : (∫ t, t ∂μ) < p₀) (hI : p₀ ≤ p₁) :
    ∃ c : ℝ, 0 < c ∧
      ∀ p ∈ Icc p₀ p₁, ∀ {m : ℤ} (hm : 0 < m) {A : ℝ}, costScale μ p hm ≤ A →
      ∀ (γ D z : ℝ), 1 ≤ D → 0 ≤ z →
        (iid μ).real (above (pieces (tube m (outerSlope μ p hm) γ D (widthAt μ p hm A)))
          p (price μ p) (z * (Real.sqrt D * A))) ≤ 2 * Real.exp (-c*z) := by
  obtain ⟨K,n,C,_,_,hC,ho⟩ := outer_connections hμ hp₀ hI 0
  let B := splitBound μ p₀ p₁
  let Q := 10000 * (8 * testScale μ p₁ ^ 2)
  let M := 4*B/weightSpread μ + 2*(Q*4^n + 32*C)
  have hB : 0 < B := splitBound_pos ..
  have hδ := weightSpread_pos hμ
  have hQ : 0 ≤ Q := by unfold Q; positivity
  have hM : 0 < M := by unfold M; positivity
  refine ⟨1/(8*M), by positivity, ?_⟩
  intro p hp m hm A hA γ D z hD hz
  let ν := outerSlope μ p hm
  let w := widthAt μ p hm A
  let S := tube m ν γ D w
  let f (x) := (iid μ).real (above (pieces S) p (price μ p) x)
  have hf : Antitone f := fun _ _ hab => measureReal_mono (above_antitone _ _ _ hab)
  have hfin := pieces_finite (tube_finite m ν γ D w)
  have hp' := hp₀.trans_le hp.1
  have hw : 0 < w := widthAt_pos hμ hp' hA
  have ha := (costScale_pos hμ hp' hm).trans_le hA
  have hs := Real.one_le_sqrt.mpr hD
  have ht : A ≤ Real.sqrt D * A := le_mul_of_one_le_left ha.le hs
  have ht' := ha.trans_le ht
  have h₀ : 4*B ≤ M * (Real.sqrt D * A) := by
    have hx := (costScale_lower hμ hp' hm).2.trans (hA.trans ht)
    have h₁ : 4*B / weightSpread μ ≤ M :=
      le_add_of_nonneg_right (by positivity)
    have h₂ : 4*B / weightSpread μ * weightSpread μ = 4*B := div_mul_cancel₀ _ hδ.ne'
    exact h₂.ge.trans (mul_le_mul h₁ hx hδ.le hM.le)
  refine quantile_exp_of_drop_bound hB hf (continuous_above hμ hfin _ _)
    (tendsto_above_atTop hμ hfin _ _) (fun _ => measureReal_nonneg)
    (fun _ => measureReal_le_one) (fun _ hx => above_interval_recurrence hμ S hp₀ hp hx)
    hM h₀ ?_ hz
  intro h _ hl hd
  obtain ⟨hlow,hup,hM',hv,hw',_,_⟩ := ho p hp hm hA
  have o : OuterRows μ p m ν w K (outerMidpoint μ p hm A) A 0 C := ⟨hlow,hup⟩
  obtain ⟨b,N,hN,hspan⟩ := o.drop_span (γ := γ) hμ ha hC hw hD hl hd
  have hs' := span_threshold_bound hμ hp' hp.2 hv hw hw' hD hN hspan
  change h/2-32*C*A ≤ Q * Real.sqrt D * (4^n*A) at hs'
  have hh := mul_le_mul_of_nonneg_left ht (show 0 ≤ 32*C by positivity)
  have hc : 2*(Q*4^n+32*C) ≤ M := le_add_of_nonneg_left (by positivity)
  linarith only [hs', hh, mul_le_mul_of_nonneg_right hc ht'.le]

end LPP.Tube
