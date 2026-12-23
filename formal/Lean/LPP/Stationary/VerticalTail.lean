module

public import LPP.Stationary.VerticalTailBounds
public import LPP.Stationary.Vertical
import Mathlib.Tactic.Linarith

/-!
# Exponential tails for vertical increments at each time, p. 35

Conditional on `ProfileComparison` at positive times. Take the midpoint
between the mean weight and the lowest price in the interval. The upper tail of the new row
and the lower tail of the input both decay exponentially in displacement
and in excess. Summing over the displacement gives a bound independent of
time, with the final weight absorbed into the prefactor.
-/

@[expose] public section
noncomputable section

open MeasureTheory

namespace LPP.Stationary

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : ℝ}

namespace VerticalTail

private theorem sum_events {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] (E : Set Ω) (A : ℕ → Set Ω) {z c : ℝ} (hc : 0 < c)
    (hcover : ∀ᵐ ω ∂ν, ω ∈ E → ∃ k, ω ∈ A k)
    (hbound : ∀ k, ν.real (A k) ≤ 3 * Real.exp (-c * k - c * z)) :
    ν.real E ≤ 3 / (1 - Real.exp (-c)) * Real.exp (-c * z) := by
  let r := Real.exp (-c)
  let b := Real.exp (-c * z)
  have hr : 0 < r := Real.exp_pos _
  have hb : 0 < b := Real.exp_pos _
  have hlt : r < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hc)
  have hs := (hasSum_geometric_of_lt_one hr.le hlt).mul_left (3*b)
  have he : 3 / (1-r) * b = ∑' k : ℕ, 3 * b * r^k := by
    rw [hs.tsum_eq, div_eq_mul_inv]
    ring
  change ν.real E ≤ 3 / (1-r) * b
  apply (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (div_nonneg (by norm_num) (sub_nonneg.mpr hlt.le)) hb.le)).mp
  rw [ofReal_measureReal, he, ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hs.summable]
  have hcvr : E ≤ᵐ[ν] ⋃ k, A k :=
    hcover.mono fun _ h he => Set.mem_iUnion.mpr (h he)
  refine (measure_mono_ae hcvr).trans ((measure_iUnion_le A).trans
    (tsum_le_tsum fun k => ?_))
  rw [← ofReal_measureReal (measure_ne_top ν (A k))]
  apply ENNReal.ofReal_le_ofReal
  refine (hbound k).trans_eq ?_
  unfold b r
  rw [mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]
  congr 2
  ring

/-- Proved for each update under just the comparison at the preceding time.
The decay rate depends only on the label interval and the mean weight. -/
theorem one_step {p₀ p₁ : ℝ} (hμ : ConditionB μ) (hp : (∫ t, t ∂μ) < p₀) (hI : p₀ ≤ p₁) :
    ∃ c : ℝ, 0 < c ∧ ∀ p ∈ Set.Icc p₀ p₁, ∀ n : ℕ, ProfileComparison μ p n → ∀ z : ℝ, 0 ≤ z →
      (profileLaw μ p (n+1) : Measure State).real {s | 1+z < fromZero (0,1) s} ≤
        3 / (1 - Real.exp (-c)) * Real.exp (-c * z) := by
  let r := (p₀ + (∫ t, t ∂μ)) / 2
  have hr : (∫ t, t ∂μ) < r := by unfold r; linarith
  have he : p₀-r = r - (∫ t, t ∂μ) := by unfold r; ring
  have hP : 0 < p₁ + 1 :=
    (profile_increment_test hμ hp (profileComparison_zero hμ hp)).positive.trans_le
      (add_le_add hI le_rfl)
  obtain ⟨a,ha,ha',c,hc,h₁,h₂,h₃,h₄⟩ := rates hP (sub_pos.mpr hr)
  rw [← he] at h₁
  refine ⟨c,hc,?_⟩
  intro p hpi n hn z hz
  have hp' := hp.trans_le hpi.1
  have hP' := (profile_increment_test hμ hp' hn).positive
  have hdiv : a/(p₁+1) ≤ a/(p+1) :=
    div_le_div_of_nonneg_left ha.le hP' (add_le_add hpi.2 le_rfl)
  have h₁' : c ≤ a/(p+1) * (p-r) - 2*a^2 :=
    h₁.trans (sub_le_sub (mul_le_mul hdiv (sub_le_sub hpi.1 le_rfl)
      (by linarith) (div_nonneg ha.le hP'.le)) le_rfl)
  have h₂' : c ≤ a/(p+1)/2 := h₂.trans (div_le_div_of_nonneg_right hdiv (by norm_num))
  let A (k : ℕ) := {ω | horizontalInput k (sample p (Shape.price μ p) n ω) ≤
    (p+1)*k - ((p-r)*k + z/2)}
  let B (k : ℕ) := {ω | r*k + z/2 < rowPassage n k ω}
  rw [profileLaw_val, map_measureReal_apply (measurable_sample _ _ _)
    (measurableSet_lt measurable_const (continuous_fromZero _).measurable)]
  apply sum_events _ (fun k => A k ∪ B k) hc
  · filter_upwards [ae_optimal hμ hp', hμ.ae_weights] with ω ho hw
    intro hv
    change 1+z < fromZero (0,1) (sample p (Shape.price μ p) (n+1) ω) at hv
    rw [sample_vertical,Nat.add_sub_cancel] at hv
    exact VerticalTail.split ho hw n r z hv
  · intro k
    have hA := input_tail hμ hp' hn k hz ha.le ha' h₁' h₂'
    have hB := row_tail hμ n k hz hr h₃ h₄
    exact (measureReal_union_le (A k) (B k)).trans
      ((add_le_add hA hB).trans_eq (by ring))

end VerticalTail

/-- The vertical tail on p. 35, uniformly over all finite times. The
constants can be chosen before assuming the comparison at positive times. -/
theorem profile_vertical_tail_interval {p₀ p₁ : ℝ} (hμ : ConditionB μ)
    (hp₀ : (∫ t, t ∂μ) < p₀) (hI : p₀ ≤ p₁) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ p ∈ Set.Icc p₀ p₁, ((∀ n : ℕ, 0 < n → ProfileComparison μ p n) → ∀ (n : ℕ) (z : ℝ), 0 ≤ z →
        (profileLaw μ p n : Measure State).real {s | z < fromZero (0,1) s} ≤
          C * Real.exp (-c * z)) := by
  obtain ⟨c,hc,hstep⟩ := VerticalTail.one_step hμ hp₀ hI
  let B := 3 / (1 - Real.exp (-c))
  have hden := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hc))
  have hB : 1 ≤ B := by
    unfold B
    rw [le_div_iff₀ hden]
    linarith [Real.exp_pos (-c)]
  have hpos := zero_lt_one.trans_le hB
  refine ⟨c,B * Real.exp c,hc,mul_pos hpos (Real.exp_pos _),?_⟩
  intro p hpi hcmp n z hz
  have hp := hp₀.trans_le hpi.1
  rw [mul_assoc, ← Real.exp_add]
  rcases le_total z 1 with h | h
  · exact measureReal_le_one.trans (one_le_mul_of_one_le_of_one_le hB
      (Real.one_le_exp (by nlinarith)))
  cases n with
  | zero =>
    rw [profileLaw_val, map_measureReal_apply (measurable_sample _ _ _)
      (measurableSet_lt measurable_const (continuous_fromZero _).measurable)]
    have he : sample p (Shape.price μ p) 0 ⁻¹' {s | z < fromZero (0,1) s} = ∅ := by
      ext ω
      simp [sample_vertical,hz]
    rw [he,measureReal_empty]
    exact mul_nonneg hpos.le (Real.exp_pos _).le
  | succ n =>
    have hn : ProfileComparison μ p n := by
      rcases n.eq_zero_or_pos with rfl | hn
      · exact profileComparison_zero hμ hp
      · exact hcmp n hn
    have he := hstep p hpi n hn (z-1) (sub_nonneg.mpr h)
    rw [show 1 + (z-1) = z by ring, show -c * (z-1) = c + -c * z by ring] at he
    exact he

/-- The single-label specialization of the uniform vertical tail. -/
theorem profile_vertical_tail (hμ : ConditionB μ) (hp : (∫ t, t ∂μ) < p)
    (hc : ∀ n : ℕ, 0 < n → ProfileComparison μ p n) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (n : ℕ) (z : ℝ), 0 ≤ z →
      (profileLaw μ p n : Measure State).real {s | z < fromZero (0,1) s} ≤
        C * Real.exp (-c * z) := by
  obtain ⟨c,C,hc',hC,hbound⟩ := profile_vertical_tail_interval hμ hp le_rfl
  exact ⟨c,C,hc',hC,hbound p ⟨le_rfl,le_rfl⟩ hc⟩

end LPP.Stationary
