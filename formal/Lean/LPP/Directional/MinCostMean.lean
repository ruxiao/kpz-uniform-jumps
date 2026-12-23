module

public import LPP.Directional.MinCostBlock
public import LPP.Directional.SeparatedMean
import Mathlib.Tactic.Linarith

/-!
# Expected positive maximum over many starts, p. 50

The two horizontal maxima cost at most a constant times the square root
of the width. The entry score at the common reference point has mean zero.
The score from zero prevents the negative part of the maximum from
costing more than the free absolute mean.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace LPP.Directional
open Stationary LowerTail Shape

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {ν : ProbabilityMeasure State}
  {p p₀ p₁ q P c C : ℝ} {m j : ℤ} {hm : 0 < m} {N w : ℕ}

private theorem block_mean (hs : ∀ z, ν.map (shift z) = ν)
    (hh : HorizontalMoments ν p (horizontalConstant P)) (hP : 0 ≤ P)
    (q : ℝ) (m j : ℤ) (hw : 0 < w) (hc : 0 < c) (hC : 0 ≤ C)
    {R : State → ℝ} {Y : ℕ → State → ℤ} (hY : ∀ i, Measurable (Y i))
    (ht : ∀ z : ℝ, 1 ≤ z → (ν : Measure State).real {s | z < R s / w} ≤
      C * Real.exp (-c * Real.sqrt z))
    (hd : ∀ᵐ s ∂(ν : Measure State), ∀ k : ℕ, R s ≤ (k:ℝ) →
      ∀ i ≤ N, |Y i s - j| ≤ (k:ℤ)) :
    Integrable (blockBoundary p q m j N Y) (ν : Measure State) ∧
      (∫ s, |blockBoundary p q m j N Y s| ∂(ν : Measure State)) ≤
        locationConstant P c C * Real.sqrt w := by
  have hf := measurable_blockBoundary p q m j N hY
  have h := location_L2 hs hh hP q m j hw hc hC hf ht
    (hd.mono fun _ h k hk => blockBoundary_le_centeredMax p q m j (h k hk))
  have hi : MemLp (blockBoundary p q m j N Y) 2 (ν : Measure State) :=
    h.trans_lt ENNReal.ofReal_lt_top
  exact ⟨hi.integrable (by norm_num), integral_abs_le_of_eLpNorm_two hf
    (mul_nonneg (locationConstant_nonneg ..) (Real.sqrt_nonneg _)) h⟩

private theorem mean_le_four_terms {Ω : Type*} [MeasurableSpace Ω] {π : Measure Ω}
    {M F B H U : Ω → ℝ} {D : ℝ}
    (hm : Measurable M) (hn : ∀ s, 0 ≤ M s)
    (hi : Integrable F π) (he : (∫ s, F s ∂π) = 0)
    (hb : Integrable B π) (hb' : (∫ s, |B s| ∂π) ≤ D)
    (hh : Integrable H π) (hh' : (∫ s, |H s| ∂π) ≤ D)
    (hu : Integrable U π) (hle : ∀ᵐ s ∂π, M s ≤ F s + |B s| + |H s| + |U s|) :
    Integrable M π ∧ (∫ s, M s ∂π) ≤ (∫ s, |U s| ∂π) + 2 * D := by
  have hg : Integrable (fun s => F s + |B s| + |H s| + |U s|) π :=
    ((hi.add hb.abs).add hh.abs).add hu.abs
  have hM := hg.mono' hm.aestronglyMeasurable (hle.mono fun s h =>
    by rwa [Real.norm_eq_abs, abs_of_nonneg (hn s)])
  refine ⟨hM,(integral_mono_ae hM hg hle).trans ?_⟩
  have h₁ : Integrable (fun s => F s + |B s|) π := hi.add hb.abs
  have h₂ : Integrable (fun s => F s + |B s| + |H s|) π := h₁.add hh.abs
  rw [integral_add h₂ hu.abs, integral_add h₁ hh.abs, integral_add hi hb.abs, he]
  linarith only [hb',hh']

/-- Uniform starting-window estimate. The integer K is fixed independently
of the height and label. -/
theorem uniform_freeStartMax_mean (hμ : ConditionB μ) (hp₀ : (∫ x, x ∂μ) < p₀)
    (hI : p₀ ≤ p₁) (K : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ p ∈ Icc p₀ p₁, ∀ {m : ℤ} (hm : 0 < m),
      let M := fun ω => max 0 (freeStartMax p (price μ p) hm (K * width μ p hm) ω)
      Integrable M (iid μ) ∧ (∫ ω, M ω ∂iid μ) ≤
        freeAbsMean μ p hm + D * Real.sqrt (width μ p hm) := by
  obtain ⟨c,C,hc,hC,ht⟩ := uniform_terminalRadius hμ hp₀ hI K
  let P := p₁ + 1
  refine ⟨2 * locationConstant P c C, mul_nonneg (by norm_num) (locationConstant_nonneg ..), ?_⟩
  intro p hp m hm M
  have hp' := hp₀.trans_le hp.1
  let w := width μ p hm
  let N := K * w
  let q := price μ p
  let j := (firstMin μ p hm:ℤ)
  have hw : 0 < w := widthAt_pos hμ hp' le_rfl
  obtain ⟨ν,hν,hh,hi,he,ha⟩ := stationary_entrances hμ hp'
  have hP : 0 ≤ P := by unfold P; linarith only [hp.2, label_pos hμ hp']
  have hh' := horizontalMoments_mono hh (show p + 1 ≤ P from add_le_add hp.2 le_rfl)
  have hr := ht hν p hp hm
  have hmono := ae_optColumn_monotone hμ hp' hν hm
  obtain ⟨hb,hb'⟩ := block_mean (N := N) hν.stationary hh' hP q 0 0 hw hc hC.le
    (Y := fun i _ => i) (fun _ => measurable_const) hr
    (hmono.mono fun _ h _ hk _ hi => (terminalRadius_bounds h j hk hi).1)
  obtain ⟨hf,hf'⟩ := block_mean (N := N) hν.stationary hh' hP q m j hw hc hC.le
    (Y := fun i => optColumn p q hm i) (fun i => measurable_optColumn p q hm i) hr
    (hmono.mono fun _ h _ hk _ hi => (terminalRadius_bounds h j hk hi).2)
  have hwts := hν.weights_preserving (μ := μ) rfl
  have hM : Measurable M := measurable_const.sup (measurable_freeStartMax ..)
  have hF : Integrable (entryScore p q m 0 j) (ν : Measure State) :=
    integrable_centered hi p q _ _
  have hle : ∀ᵐ s ∂(ν : Measure State), M (weights s) ≤
      entryScore p q m 0 j s + |startBoundary p q N s| + |finishBoundary p q hm j N s| +
        |optScore p q hm 0 s| := ha.mono fun _ h => freeStartMax_pos_le (h m hm) j N
  obtain ⟨hMi,hMb⟩ := mean_le_four_terms (hM.comp hwts.measurable) (fun _ => le_max_left _ _)
    hF (integral_entryScore hi he m 0 j) hb hb' hf hf'
    (integrable_optScore hμ hp' hν hm 0) hle
  refine ⟨(hwts.integrable_comp hM.aestronglyMeasurable).mp hMi, ?_⟩
  have heq := integral_map_of_stronglyMeasurable hwts.measurable (μ := (ν : Measure State))
    hM.stronglyMeasurable
  rw [hwts.map_eq] at heq
  rw [heq, mul_assoc]
  rw [optScore_abs_integral hν] at hMb
  exact hMb

end LPP.Directional
