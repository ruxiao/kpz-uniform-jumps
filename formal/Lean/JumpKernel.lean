import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

noncomputable section
open scoped BigOperators

namespace KpzJumpAudit

def decay (δ : ℝ) (i j : ℤ) : ℝ := Real.exp (-δ*|(i:ℝ)-(j:ℝ)|)

theorem decay_nonneg (δ : ℝ) (i j : ℤ) : 0 ≤ decay δ i j :=
  (Real.exp_pos _).le

theorem decay_rows (δ : ℝ) (hδ : 0 < δ) :
    ∃ Z : ℝ, 1 ≤ Z ∧ ∀ (s : Finset ℤ) (i : ℤ),
      ∑ j ∈ s, decay δ i j ≤ Z := by
  let f (j : ℤ) := Real.exp (-δ*|(j:ℝ)|)
  have hg : Summable (fun n : ℕ => Real.exp (-δ)^n) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))
  have hf : Summable f := by
    rw [summable_int_iff_summable_nat_and_neg]
    constructor <;> convert hg using 1 <;> funext n
    · simp [f,abs_of_nonneg (show (0:ℝ)≤n by positivity),←Real.exp_nat_mul,mul_comm]
    · simp [f,abs_neg,abs_of_nonneg (show (0:ℝ)≤n by positivity),←Real.exp_nat_mul,mul_comm]
  refine ⟨max 1 (∑' j,f j),le_max_left ..,?_⟩
  intro s i
  let e : ℤ ↪ ℤ := ⟨fun j => j-i,by intro a b h; change a-i=b-i at h; omega⟩
  have he : (∑ j ∈ s, decay δ i j) = ∑ j ∈ s.map e, f j := by
    rw [Finset.sum_map]
    apply Finset.sum_congr rfl
    intro j _
    unfold decay f
    change Real.exp (-δ*|(i:ℝ)-(j:ℝ)|) = Real.exp (-δ*|((j-i:ℤ):ℝ)|)
    rw [Int.cast_sub,abs_sub_comm]
  rw [he]
  exact (hf.sum_le_tsum _ (fun j _ => (Real.exp_pos _).le)).trans (le_max_right ..)

theorem double_decay_split (δ : ℝ) (hδ : 0 ≤ δ) (i k j : ℤ) :
    decay (2*δ) i k * decay δ k j ≤ decay δ i j * decay δ i k := by
  unfold decay
  rw [←Real.exp_add,←Real.exp_add,Real.exp_le_exp]
  have h : |(i:ℝ)-(j:ℝ)| ≤ |(i:ℝ)-(k:ℝ)|+|(k:ℝ)-(j:ℝ)| := by
    simpa only [show (i:ℝ)-(k:ℝ)+((k:ℝ)-(j:ℝ))=(i:ℝ)-(j:ℝ) by ring]
      using abs_add_le ((i:ℝ)-(k:ℝ)) ((k:ℝ)-(j:ℝ))
  nlinarith only [mul_le_mul_of_nonneg_left h hδ]

/-- Iterate time-inhomogeneous positive transition matrices on any finite
integer bin set. The exponential decay is retained after convolution,
with a uniform growth constant independent of the bin set. -/
def kernelChain (s : Finset ℤ) (M : ℕ → ℤ → ℤ → ℝ) : ℕ → ℤ → ℤ → ℝ
  | 0,i,j => if i=j then 1 else 0
  | n+1,i,j => ∑ k ∈ s, M n i k * kernelChain s M n k j

theorem kernelChain_nonneg (s : Finset ℤ) (M : ℕ → ℤ → ℤ → ℝ)
    (hM : ∀ n i j, 0 ≤ M n i j) (n : ℕ) (i j : ℤ) :
    0 ≤ kernelChain s M n i j := by
  induction n generalizing i with
  | zero => simp [kernelChain]; split <;> norm_num
  | succ n ih =>
      exact Finset.sum_nonneg fun k _ => mul_nonneg (hM n i k) (ih k)

theorem kernelChain_bound (δ C Z : ℝ) (hδ : 0 ≤ δ) (hC : 0 ≤ C) (hZ : 0 ≤ Z)
    (s : Finset ℤ) (M : ℕ → ℤ → ℤ → ℝ)
    (hM : ∀ n i j, 0 ≤ M n i j)
    (hrow : ∀ i, ∑ j ∈ s, decay δ i j ≤ Z)
    (hdec : ∀ n i j, M n i j ≤ C*decay (2*δ) i j)
    (n : ℕ) (i j : ℤ) :
    kernelChain s M n i j ≤ (C*Z)^n*decay δ i j := by
  induction n generalizing i with
  | zero =>
      by_cases h : i=j
      · subst j; simp [kernelChain,decay]
      · simp [kernelChain,h,decay]; positivity
  | succ n ih =>
      change (∑ k ∈ s, M n i k * kernelChain s M n k j) ≤ _
      calc
        _ ≤ ∑ k ∈ s, C*decay (2*δ) i k*((C*Z)^n*decay δ k j) := by
          apply Finset.sum_le_sum
          intro k _
          exact mul_le_mul (hdec n i k) (ih k)
            (kernelChain_nonneg s M hM n k j) (mul_nonneg hC (decay_nonneg ..))
        _ ≤ ∑ k ∈ s, (C*(C*Z)^n*decay δ i j)*decay δ i k := by
          apply Finset.sum_le_sum
          intro k _
          have hp := mul_le_mul_of_nonneg_left (double_decay_split δ hδ i k j)
            (show 0≤C*(C*Z)^n by positivity)
          convert hp using 1 <;> ring
        _ = (C*(C*Z)^n*decay δ i j)*(∑ k ∈ s,decay δ i k) := by rw [Finset.mul_sum]
        _ ≤ (C*(C*Z)^n*decay δ i j)*Z :=
          mul_le_mul_of_nonneg_left (hrow i) (by unfold decay; positivity)
        _ = _ := by rw [pow_succ]; ring

#print axioms decay_rows
#print axioms kernelChain_bound
end KpzJumpAudit
