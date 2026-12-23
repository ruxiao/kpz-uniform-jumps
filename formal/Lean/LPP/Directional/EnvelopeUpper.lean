module

public import LPP.Directional.EnvelopeBasic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform score envelope above the minimizing displacement, p. 49

At height `m-1` the reference line of slope `j/m` differs from the column
`j` by just that slope. It is bounded uniformly on a compact price interval.
Every endpoint exceeding the penalized threshold gives an actual piece in
the deviation event, so we need no union bound over endpoints.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace LPP.Directional
open LowerTail Shape Tube

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p p₀ p₁ c C B z : ℝ} {m : ℤ} {hm : 0 < m}

private theorem envelope_subset (hw : 0 < width μ p hm)
    (hB : |outerSlope μ p hm| ≤ B) (hc : 0 < c) (hz : 0 ≤ z) :
    {ω | ENNReal.ofReal z < extendedEnvelope μ p hm c ω} ⊆
      deviation m (outerSlope μ p hm) 0 (width μ p hm) p (price μ p)
        (costScale μ p hm) c (z - c*B) := by
  intro ω hω
  change ENNReal.ofReal z < extendedEnvelope μ p hm c ω at hω
  unfold extendedEnvelope at hω
  obtain ⟨y,hy⟩ := lt_iSup_iff.mp hω
  have h := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hz).mp hy
  let ν := outerSlope μ p hm
  let v : Site := (y,m-1)
  let w := width μ p hm
  have hw' : 1 ≤ (w:ℝ) := by exact_mod_cast hw
  have hw₀ : 0 < (w:ℝ) := zero_lt_one.trans_le hw'
  have hk : ((0,0) : Site) ≤ v := ⟨Int.natCast_nonneg _, by dsimp [v]; omega⟩
  obtain ⟨a,ha⟩ := exists_optimal_piece ω p (price μ p) hk
  let b : Piece := ⟨(0,0),v,a⟩
  refine ⟨b,le_rfl,by dsimp [b,v]; omega,?_,v,a.visits_end,?_⟩
  · simp [b,position]
  have hn : ν * (m:ℝ) = firstMin μ p hm :=
    div_mul_cancel₀ _ (Int.cast_pos.mpr hm).ne'
  have he : position ν v = (y:ℝ) - firstMin μ p hm + ν := by
    simp only [position,v,Int.cast_natCast,Int.cast_sub,Int.cast_one]
    linarith only [hn]
  have ht : |(y:ℝ) - firstMin μ p hm| ≤ |position ν v| + B*w := by
    have hν : |ν| ≤ B*w :=
      hB.trans (le_mul_of_one_le_right ((abs_nonneg _).trans hB) hw')
    simpa only [he,add_sub_cancel_right] using
      (abs_sub (position ν v) ν).trans (add_le_add le_rfl hν)
  have hd : c * |(y:ℝ) - firstMin μ p hm| / w ≤ c * |position ν v| / w + c*B := by
    rw [div_le_iff₀ hw₀,add_mul,div_mul_cancel₀ _ hw₀.ne']
    linarith only [mul_le_mul_of_nonneg_left ht hc.le]
  have he' : b.score ω p (price μ p) =
      endpointValue ω p (price μ p) hm (Int.natCast_nonneg y) := ha
  rw [he',sub_zero]
  unfold penalizedScore at h
  unfold w ν at hd
  linarith only [h,hd]

/-- The cost of moving the reference line by the last row is a fixed
multiplicative constant in the exponential tail. -/
theorem uniform_extendedEnvelope (hμ : ConditionB μ) (hp₀ : (∫ x, x ∂μ) < p₀)
    (hI : p₀ ≤ p₁) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ p ∈ Icc p₀ p₁, ∀ {m : ℤ} (hm : 0 < m),
      ∀ z : ℝ, 0 ≤ z →
        (iid μ).real {ω | ENNReal.ofReal z < extendedEnvelope μ p hm c ω} ≤
          C * Real.exp (-c*z) := by
  obtain ⟨B,hB,hν⟩ := exists_outerSlope_bound hμ hp₀
  obtain ⟨θ,c,_,hc,h⟩ := uniform_deviation hμ hp₀ hI
  let D := max 1 (12 * restBound)
  have hD : 1 ≤ D := le_max_left _ _
  refine ⟨c, D * Real.exp (c^2*B), hc, mul_pos (zero_lt_one.trans_le hD) (Real.exp_pos _), ?_⟩
  intro p hp m hm z hz
  have hw : 0 < width μ p hm := widthAt_pos hμ (hp₀.trans_le hp.1) (hm := hm) le_rfl
  refine (measureReal_mono (envelope_subset hw (hν p hp.1 hm) hc hz)).trans ?_
  rw [mul_assoc, ← Real.exp_add, show c^2*B + -c*z = -c*(z-c*B) by ring]
  rcases le_total 0 (z - c*B) with ht | ht
  · exact ((h p hp hm le_rfl).1 0 _ ht).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
  · exact measureReal_le_one.trans (one_le_mul_of_one_le_of_one_le hD
      (Real.one_le_exp (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hc.le) ht)))

private theorem finite_of_exp_tail (hc : 0 < c)
    (ht : ∀ z : ℝ, 0 ≤ z →
      (iid μ).real {ω | ENNReal.ofReal z < extendedEnvelope μ p hm c ω} ≤
        C * Real.exp (-c*z)) : ∀ᵐ ω ∂iid μ, extendedEnvelope μ p hm c ω ≠ ∞ := by
  rw [ae_iff, ← measureReal_eq_zero_iff]
  have htend : Tendsto (fun z : ℝ => C * Real.exp (-c*z)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,id_eq,neg_mul,mul_zero] using
      (tendsto_const_nhds (x := C)).mul
        (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hc))
  refine le_antisymm (ge_of_tendsto htend ?_) measureReal_nonneg
  filter_upwards [eventually_ge_atTop (0:ℝ)] with z hz
  refine le_trans (measureReal_mono ?_) (ht z hz)
  intro ω hω
  change ENNReal.ofReal z < extendedEnvelope μ p hm c ω
  rw [not_not.mp hω]
  exact ENNReal.ofReal_lt_top

/-- A single upper bound for every terminal column in the slab. -/
structure ScoreControl (μ : Measure ℝ) [IsProbabilityMeasure μ] (p : ℝ)
    (hm : 0 < m) (c C : ℝ) : Prop where
  finite : ∀ᵐ ω ∂iid μ, extendedEnvelope μ p hm c ω ≠ ∞
  dominates : ∀ᵐ ω ∂iid μ, ∀ y : ℕ,
    endpointValue ω p (price μ p) hm (Int.natCast_nonneg y) / costScale μ p hm ≤
      scoreEnvelope μ p hm c ω - c * |(y:ℝ) - firstMin μ p hm| / width μ p hm
  tail : ∀ z : ℝ, 0 ≤ z → (iid μ).real {ω | z < scoreEnvelope μ p hm c ω} ≤
    C * Real.exp (-c*z)

theorem uniform_scoreEnvelope (hμ : ConditionB μ) (hp₀ : (∫ x, x ∂μ) < p₀)
    (hI : p₀ ≤ p₁) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ p ∈ Icc p₀ p₁, ∀ {m : ℤ} (hm : 0 < m),
      ScoreControl μ p hm c C := by
  obtain ⟨c,C,hc,hC,h⟩ := uniform_extendedEnvelope hμ hp₀ hI
  refine ⟨c,C,hc,hC,?_⟩
  intro p hp m hm
  have ht := h p hp hm
  have hf := finite_of_exp_tail hc ht
  refine ⟨hf, ?_, ?_⟩
  · filter_upwards [hf] with ω hω y
    rw [le_sub_iff_add_le]
    change penalizedScore μ p hm c y ω ≤ scoreEnvelope μ p hm c ω
    refine (ENNReal.ofReal_le_ofReal_iff (scoreEnvelope_nonneg μ p hm c ω)).mp ?_
    rw [scoreEnvelope, ENNReal.ofReal_toReal hω]
    exact le_iSup (fun j => ENNReal.ofReal (penalizedScore μ p hm c j ω)) y
  · intro z hz
    refine le_trans (measureReal_mono ?_) (ht z hz)
    intro ω hω
    exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hz).mpr
      (show z < scoreEnvelope μ p hm c ω from hω)).trans_le ENNReal.ofReal_toReal_le

end LPP.Directional
