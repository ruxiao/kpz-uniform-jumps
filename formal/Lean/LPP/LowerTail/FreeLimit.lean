module

public import LPP.LowerTail.Window
public import LPP.LowerTail.Bounds
public import LPP.Shape.Support

/-!
# The free terminal, pp. 36–37

Use the bound on the mean of each finite maximum to justify the limit.
After subtracting the zero-displacement score, the maxima are increasing
and nonnegative. This gives a real integrable version of the supremum.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace LPP.LowerTail
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p q : ℝ} {m : ℤ} {hm : 0 < m}

def gain (p q : ℝ) (hm : 0 < m) (ω : Site → ℝ) : ℝ≥0∞ :=
  ⨆ n : ℕ, ENNReal.ofReal (windowValue ω p q hm n - windowValue ω p q hm 0)

def freeScore (p q : ℝ) (hm : 0 < m) (ω : Site → ℝ) : ℝ :=
  (gain p q hm ω).toReal + windowValue ω p q hm 0

theorem measurable_gain (p q : ℝ) (hm : 0 < m) : Measurable (gain p q hm) :=
  Measurable.iSup fun n =>
    ((measurable_window p q hm n).sub (measurable_window p q hm 0)).ennreal_ofReal

theorem measurable_freeScore (p q : ℝ) (hm : 0 < m) : Measurable (freeScore p q hm) :=
  (measurable_gain p q hm).ennreal_toReal.add (measurable_window p q hm 0)

private theorem gain_mono (ω : Site → ℝ) (p q : ℝ) (hm : 0 < m) :
    Monotone (fun n => ENNReal.ofReal (windowValue ω p q hm n - windowValue ω p q hm 0)) :=
  fun _ _ h => ENNReal.ofReal_le_ofReal (sub_le_sub (window_mono ω p q hm h) le_rfl)

theorem gain_mass (hμ : ConditionB μ)
    (h : ∀ n, (∫ ω, windowValue ω p q hm n ∂iid μ) ≤ 0) :
    ∫⁻ ω, gain p q hm ω ∂iid μ ≤ ENNReal.ofReal (-(∫ ω, windowValue ω p q hm 0 ∂iid μ)) := by
  have hi := integrable_window hμ p q hm
  let f (n : ℕ) (ω : Site → ℝ) :=
    ENNReal.ofReal (windowValue ω p q hm n - windowValue ω p q hm 0)
  have hfm (n) : Measurable (f n) :=
    ((measurable_window p q hm n).sub (measurable_window p q hm 0)).ennreal_ofReal
  have hf : Monotone f := fun _ _ h ω => gain_mono ω p q hm h
  change (∫⁻ ω, ⨆ n, f n ω ∂iid μ) ≤ _
  rw [lintegral_iSup hfm hf]
  refine iSup_le fun n => ?_
  have hpos : 0 ≤ᵐ[iid μ] (fun ω => windowValue ω p q hm n - windowValue ω p q hm 0) :=
    Eventually.of_forall fun ω => sub_nonneg.mpr (window_mono ω p q hm (Nat.zero_le n))
  unfold f
  rw [← ofReal_integral_eq_lintegral_ofReal
    (f := fun ω => windowValue ω p q hm n - windowValue ω p q hm 0)
    ((hi n).sub (hi 0)) hpos, integral_sub (hi n) (hi 0)]
  exact ENNReal.ofReal_le_ofReal (by linarith only [h n])

theorem window_tendsto {ω : Site → ℝ} (h : gain p q hm ω ≠ ∞) :
    Tendsto (windowValue ω p q hm) atTop (𝓝 (freeScore p q hm ω)) := by
  have ht := (ENNReal.tendsto_toReal h).comp (tendsto_atTop_iSup (gain_mono ω p q hm))
  refine (ht.add_const (windowValue ω p q hm 0)).congr fun n => ?_
  simp only [Function.comp_apply, ENNReal.toReal_ofReal (sub_nonneg.mpr
    (window_mono ω p q hm (Nat.zero_le n))), sub_add_cancel]

theorem freeScore_eq {ω : Site → ℝ} (h : gain p q hm ω ≠ ∞) :
    freeValue ω p q hm = ↑(freeScore p q hm ω) := by
  have ht := isLUB_of_tendsto_atTop (window_mono ω p q hm) (window_tendsto h)
  have hb : freeValue ω p q hm ≤ ↑(freeScore p q hm ω) := by
    rw [freeValue, ciSup_le_iff (OrderTop.bddAbove _)]
    intro n
    exact WithTop.coe_le_coe.mpr ((endpoint_le_window _ _ _ _ (le_refl n)).trans (ht.1 ⟨n,rfl⟩))
  obtain ⟨u,hu⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top (by simp) hb)
  have he : freeValue ω p q hm = ↑u := hu.symm
  apply le_antisymm hb
  rw [he, WithTop.coe_le_coe]
  apply ht.2
  rintro _ ⟨n,rfl⟩
  obtain ⟨i, -, hi⟩ := window_attained ω p q hm n
  rw [hi]
  exact (free_le_iff he _).mp le_rfl i

/-- Finiteness and integrability follow from the bounded-window estimates.
There is no uniform-integrability premise. -/
theorem freeScore_of_windows (hμ : ConditionB μ)
    (h : ∀ n, windowMean μ p q hm n ≤ 0) :
    (∀ᵐ ω ∂iid μ, freeValue ω p q hm = ↑(freeScore p q hm ω)) ∧
    Integrable (freeScore p q hm) (iid μ) ∧
    (∫ ω, freeScore p q hm ω ∂iid μ) ≤ 0 ∧
    Tendsto (windowMean μ p q hm) atTop (𝓝 (∫ ω, freeScore p q hm ω ∂iid μ)) := by
  have hf := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (gain_mass hμ (p := p) (q := q) (hm := hm) h)
  have hg := measurable_gain p q hm
  have ha := ae_lt_top hg hf
  have hi : Integrable (freeScore p q hm) (iid μ) :=
    (integrable_toReal_of_lintegral_ne_top hg.aemeasurable hf).add (integrable_window hμ p q hm 0)
  have ht : Tendsto (windowMean μ p q hm) atTop (𝓝 (∫ ω, freeScore p q hm ω ∂iid μ)) :=
    integral_tendsto_of_tendsto_of_monotone (integrable_window hμ p q hm) hi
      (Eventually.of_forall fun ω => window_mono ω p q hm)
      (ha.mono fun _ hw => window_tendsto hw.ne)
  exact ⟨ha.mono fun _ hw => freeScore_eq hw.ne, hi, le_of_tendsto' ht h, ht⟩

end LPP.LowerTail
