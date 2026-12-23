import JumpKernel

noncomputable section
open scoped BigOperators
namespace KpzJumpAudit

/-- Only the bins that the finite paths can actually visit need a bound. -/
theorem kernelChain_bound_local (δ C Z : ℝ) (hδ : 0≤δ) (hC : 0≤C) (hZ : 0≤Z)
    (s : Finset ℤ) (M : ℕ → ℤ → ℤ → ℝ)
    (hM : ∀ n i j,0≤M n i j)
    (hrow : ∀ i, ∑ j ∈ s,decay δ i j≤Z)
    (m : ℕ)
    (hdec : ∀ n<m,∀ i∈s,∀ j∈s,M n i j≤C*decay (2*δ) i j)
    (n : ℕ) (hn : n≤m) (i j : ℤ) (hi : i∈s) :
    kernelChain s M n i j≤(C*Z)^n*decay δ i j := by
  induction n generalizing i with
  | zero =>
    by_cases h : i=j
    · subst j; simp [kernelChain,decay]
    · simp [kernelChain,h,decay]; positivity
  | succ n ih =>
    change (∑ k ∈ s,M n i k*kernelChain s M n k j)≤_
    calc
      _ ≤ ∑ k ∈ s,C*decay (2*δ) i k*((C*Z)^n*decay δ k j) := by
        apply Finset.sum_le_sum
        intro k hk
        exact mul_le_mul (hdec n (by omega) i hi k hk) (ih (by omega) k hk)
          (kernelChain_nonneg s M hM n k j) (mul_nonneg hC (decay_nonneg ..))
      _ ≤ ∑ k ∈ s,(C*(C*Z)^n*decay δ i j)*decay δ i k := by
        apply Finset.sum_le_sum
        intro k _
        have hp := mul_le_mul_of_nonneg_left (double_decay_split δ hδ i k j)
          (show 0≤C*(C*Z)^n by positivity)
        convert hp using 1 <;> ring
      _ = (C*(C*Z)^n*decay δ i j)*(∑ k ∈ s,decay δ i k) := by rw [Finset.mul_sum]
      _ ≤ (C*(C*Z)^n*decay δ i j)*Z :=
        mul_le_mul_of_nonneg_left (hrow i) (by unfold decay; positivity)
      _ = _ := by rw [pow_succ];ring

#print axioms kernelChain_bound_local
end KpzJumpAudit
