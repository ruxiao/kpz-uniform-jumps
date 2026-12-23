module

public import LPP.LowerTail.SlabCount
public import LPP.LowerTail.SlabScale
public import LPP.LowerTail.SlabExtend
public import LPP.LowerTail.SlabSuffix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A block of starting columns, pp. 43–44

Use the same K disjoint test slabs for each starting window. Extend through a
successful test to the fixed final row (2K+1)m, and control multiplicities by
the second moment of the number of successful tests. This avoids a stopping
time and auxiliary coins.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace LPP.LowerTail
open Shape

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {m : ℤ} {p P V z : ℝ} {K j : ℕ}

def testBase (m : ℤ) (l j : ℕ) : Site := ((↑(j*l) : ℤ), (j : ℤ)*m)

variable (hμ : ConditionB μ) (hp : (∫ x, x ∂μ) < p) (hpP : p ≤ P)
  {hm : 0 < m} (hV : costScale μ p hm ≤ V) (hK : 0 < K) (hz : (K : ℝ) * testScale μ P ≤ z)
include hμ hp hpP hV hK hz

theorem test_extend (hl : K ≤ j) (hu : j < 2*K) :
    let N := K * widthAt μ p hm V
    let A := slabTest p (price μ p) hm N (z*V) (testBase m (bandLeft μ p hm V) j)
    (iid μ).real A / 2 ≤ (iid μ).real (A ∩ freeHigh p (price μ p)
      (mul_pos (Int.natCast_pos.mpr (show 0 < 2*K+1 by omega)) hm) (z*V/2)) := by
  intro N A
  let l := bandLeft μ p hm V
  have h0 := (costScale_pos hμ hp hm).trans_le hV
  have hz0 := lt_of_lt_of_le (mul_pos (Nat.cast_pos.mpr hK)
    (lt_of_lt_of_le (by norm_num) (testScale_lower hμ P))) hz
  have hZ : 0 < z*V := mul_pos hz0 h0
  have hr := mul_pos (Int.natCast_pos.mpr (hK.trans_le hl)) hm
  have hf := mul_pos (Int.natCast_pos.mpr (show 0 < 2*K-j by omega)) hm
  have h1 := slab_prefix (a := j*l) (N := N) hμ hp hr hm hZ
    (test_prefix_cost hμ hp hV hK hz hpP hl hu)
  have h2 := slab_suffix hμ hp (add_pos hr hm) hf hZ
    (test_free_cost hμ hp hV hK hz (show 0 < 2*K-j by omega) (by omega))
    (A := A) (measurableSet_slabTest ..) (by
      intro ω η h
      exact slabTest_congr_rows _ _ hm _ _ _ fun v _ hv => h v hv)
  have hh : (j:ℤ)*m + m + ((↑(2*K-j) : ℤ)*m) = (↑(2*K+1) : ℤ)*m := by
    rw [Nat.cast_sub hu.le]
    push_cast
    ring
  have hf' : freeHigh p (price μ p) (add_pos (add_pos hr hm) hf) (z*V/2) =
      freeHigh p (price μ p) (mul_pos (Int.natCast_pos.mpr (show 0 < 2*K+1 by omega)) hm)
        (z*V/2) := by simp only [hh]
  rw [hf'] at h2
  refine le_trans ?_ h2
  change (3/4) * (iid μ).real A ≤ (iid μ).real (A ∩ _) at h1
  linarith only [h1, measureReal_nonneg (μ := iid μ) (s := A)]

theorem slab_block_bound :
    (K : ℝ) * (iid μ).real {ω | z*V < freeStartMax p (price μ p) hm
      (K * widthAt μ p hm V) ω} ≤ 2 := by
  let l := bandLeft μ p hm V
  let N := K * widthAt μ p hm V
  let B (j : ℕ) := slabTest p (price μ p) hm N (z*V) (testBase m l j)
  let u := (iid μ).real {ω | z*V < freeStartMax p (price μ p) hm N ω}
  have hu (j) : (iid μ).real (B j) = u := slabTest_law ..
  have he (i j : ℕ) (hij : i < j) : (iid μ).real (B i ∩ B j) = u * u := by
    have h : (testBase m l i).2 + m ≤ (testBase m l j).2 := by
      change (i:ℤ)*m + m ≤ (j:ℤ)*m
      rw [← add_one_mul]
      exact mul_le_mul_of_nonneg_right (by omega) hm.le
    exact (slabTest_inter μ p (price μ p) hm N (z*V) h).trans
      (congrArg₂ (· * ·) (hu i) (hu j))
  let s := Finset.Ico K (2*K)
  have hcard : s.card = K := by rw [show s = Finset.Ico K (2*K) from rfl, Nat.card_Ico]; omega
  change (K:ℝ) * u ≤ 2
  have hh := test_rare hμ hp hV hK hz
  refine le_trans (le_of_eq (congrArg (fun n : ℕ => (n:ℝ)*u) hcard.symm))
    (slab_count s B (fun i _ => measurableSet_slabTest ..)
      (measurableSet_freeHigh ..) (fun i _ => hu i) ?_ ?_ hh)
  · intro i _ j _ hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact (he i j h).le
    · rw [inter_comm]
      exact (he j i h).le
  · intro j hj
    obtain ⟨hl,hu'⟩ := Finset.mem_Ico.mp hj
    rw [← hu j]
    exact test_extend hμ hp hpP hV hK hz hl hu'

end LPP.LowerTail
