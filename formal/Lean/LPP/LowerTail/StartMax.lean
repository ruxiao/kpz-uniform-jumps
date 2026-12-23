module

public import LPP.LowerTail.Starts
public import LPP.LowerTail.MedianCrossing
import Mathlib.Tactic.Linarith

/-! # Many possible starts and the cost of a short connection, pp. 41–42 -/

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace LPP.LowerTail
open Shape

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {m r : ℤ} {p T : ℝ} {N K : ℕ}

theorem freeStartMax_cover (hμ : ConditionB μ) (hp : (∫ x, x ∂μ) < p)
    (hm : 0 < m) (hr : 0 < r) (hN : N < K * width μ p hm) (T : ℝ) :
    (iid μ).real {ω | (2+T) * costScale μ p hm <
      freeStartMax p (price μ p) hr N ω} ≤
        K * (iid μ).real (bandExcess μ p hm hr T) := by
  let w := width μ p hm
  have hw : 0 < w := widthAt_pos hμ hp le_rfl
  obtain ⟨a,b,hab,he,hw'⟩ := costBand_interval hμ hp (hm := hm) le_rfl
  change w = b + 1 - a at hw'
  let A := bandExcess μ p hm hr T
  let d := fun k : ℕ => (((k*w : ℕ) : ℤ)-a,-m)
  let F : ℕ → Set (Site → ℝ) := fun k => translate (d k) ⁻¹' A
  have hF (k : ℕ) : (iid μ).real (F k) = (iid μ).real A := by
    have ht := iid_translate μ (d k)
    unfold F
    rw [← map_measureReal_apply ht.measurable (measurableSet_bandExcess μ p hm hr T),
      ht.map_eq]
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le (Finset.range K) F).trans ?_)
  · intro ω hω
    obtain ⟨i,hi,hv⟩ := freeStartMax_attained p (price μ p) hr N ω
    let k := i / w
    have hk : k < K := (Nat.div_lt_iff_lt_mul hw).mpr (hi.trans_lt hN)
    refine mem_iUnion₂.mpr ⟨k,Finset.mem_range.mpr hk,a + i%w,?_,?_⟩
    · rw [he]
      have := Nat.mod_lt i hw
      exact ⟨by omega, by omega⟩
    · have ht : translate (↑(a+i%w),m) (translate (d k) ω) = translate (i,0) ω := by
        have hie : i % w + k*w = i := by simpa only [k, Nat.mul_comm w] using Nat.mod_add_div i w
        have ha : ((↑(a+i%w),m) : Site) + d k = ((i : ℤ),0) := by
          ext <;> simp [d]
          omega
        funext v
        simp only [translate, add_assoc, ha]
      change (2+T) * costScale μ p hm < freeStartMax p (price μ p) hr N ω at hω
      rw [hv] at hω
      change (2+T) * costScale μ p hm <
        freeScore p (price μ p) hr (translate (↑(a+i%w),m) (translate (d k) ω))
      rw [ht]
      exact hω
  · simp [hF, A]

theorem freeStartMax_tail (hμ : ConditionB μ) (hp : (∫ x, x ∂μ) < p)
    (hm : 0 < m) (hr : 0 < r) (hrm : r ≤ 3*m) (hN : N < K * width μ p hm) (hT : 0 < T) :
    (iid μ).real {ω | (2+T) * costScale μ p hm <
      freeStartMax p (price μ p) hr N ω} ≤ K * (16 / T) := by
  refine (freeStartMax_cover hμ hp hm hr hN T).trans (mul_le_mul_of_nonneg_left ?_
    (Nat.cast_nonneg _))
  have hA := costScale_pos hμ hp hm
  rw [le_div_iff₀ hT]
  apply le_of_mul_le_mul_right _ hA
  rw [mul_assoc]
  exact (bandExcess_mul hμ hp hm hr T).trans
    (freeAbsMean_short hμ hp hm (add_pos hm hr) (by omega))

variable {B : ℝ} {y : ℕ}

def crossingCost (B : ℝ) (K : ℕ) := 4 * ((2*B + 2 + 512*K) * 32 + 16 * 32^2)

theorem cost_of_crossing (hμ : ConditionB μ) (hp : (∫ x, x ∂μ) < p)
    (hm : 0 < m) (hr : 0 < r) (hrm : r ≤ 3*m) (hN : N < K * width μ p hm)
    (hB : 0 ≤ B)
    (hc : 1 / 16 ≤ (iid μ).real {ω | 2 * (-(B * costScale μ p hm)) ≤
      endpointValue ω p (price μ p) hr (Int.natCast_nonneg y) +
        freeStartMax p (price μ p) hr N ω}) :
    endpointCost μ p hr y ≤ crossingCost B K * costScale μ p hm := by
  let A := costScale μ p hm
  let q := price μ p
  let H : ℝ := (2*B + 2 + 512*K) * A
  have hA : 0 < A := costScale_pos hμ hp hm
  have hH : 0 ≤ H := by unfold H; positivity
  have hk : 0 < (K : ℝ) := by
    have hk : 0 < K := Nat.pos_of_ne_zero (by intro he; simp [he] at hN)
    exact_mod_cast hk
  have he := freeStartMax_tail hμ hp hm hr hrm hN
    (show 0 < 512 * (K : ℝ) by positivity)
  have hh : (K : ℝ) * (16 / (512 * K)) = 1/32 := by field_simp; ring
  rw [hh] at he
  have hl : 1 / 32 ≤ (iid μ).real {ω | -H ≤ endpointValue ω p q hr
      (Int.natCast_nonneg y)} := by
    let X := {ω | -H ≤ endpointValue ω p q hr (Int.natCast_nonneg y)}
    let Y := {ω | (2+512*K) * A < freeStartMax p q hr N ω}

    have ht : 1 / 16 ≤ (iid μ).real X + (iid μ).real Y := by
      refine hc.trans ((measureReal_mono ?_ (measure_ne_top _ _)).trans
        (measureReal_union_le X Y))
      intro ω hω
      change 2 * (-(B*A)) ≤ endpointValue ω p q hr (Int.natCast_nonneg y) +
        freeStartMax p q hr N ω at hω
      by_cases hy : ω ∈ Y
      · exact Or.inr hy
      · have hu : freeStartMax p q hr N ω ≤ (2+512*K)*A := le_of_not_gt hy
        left
        change -((2*B+2+512*K) * A) ≤ _
        linarith only [hω, hu]
    change (iid μ).real Y ≤ 1 / 32 at he
    change 1 / 32 ≤ (iid μ).real X
    linarith only [ht, he]
  have h := endpoint_cost_bound hμ hp hr (Int.natCast_nonneg y) hH (by norm_num : (0:ℝ) < 1/32) hl
  have hd := freeAbsMean_short hμ hp hm hr (by omega)
  refine h.trans ?_
  unfold H A crossingCost
  norm_num [div_eq_mul_inv]
  linarith only [hd]

end LPP.LowerTail
