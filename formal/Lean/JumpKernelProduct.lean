import JumpKernel
import JumpFreeMean

noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace KpzJumpAudit
open FiniteLPP

theorem kernelChain_measurable {Ω : Type*} [MeasurableSpace Ω]
    (s : Finset ℤ) (M : ℕ → ℤ → ℤ → Ω → ℝ)
    (hm : ∀ n i j,Measurable (M n i j)) (n : ℕ) (i j : ℤ) :
    Measurable (fun ω => kernelChain s (fun n i j => M n i j ω) n i j) := by
  induction n generalizing i with
  | zero => exact measurable_const
  | succ n ih =>
    change Measurable (fun ω => ∑ k ∈ s, M n i k ω * kernelChain s (fun n i j => M n i j ω) n k j)
    exact Finset.measurable_sum _ fun k _ => (hm n i k).mul (ih k)

theorem kernelChain_read {ι α : Type*}
    (s : Finset ℤ) (M : ℕ → ℤ → ℤ → (ι → α) → ℝ) (S : ℕ → Set ι)
    (hr : ∀ n i j ω ω',EqOn ω ω' (S n) → M n i j ω=M n i j ω')
    (n : ℕ) (i j : ℤ) (ω ω' : ι → α)
    (he : EqOn ω ω' {v | ∃ m<n,v∈S m}) :
    kernelChain s (fun k i j => M k i j ω) n i j =
      kernelChain s (fun k i j => M k i j ω') n i j := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    simp only [kernelChain]
    apply Finset.sum_congr rfl
    intro k _
    rw [hr n i k ω ω' (fun v hv => he ⟨n,by omega,hv⟩)]
    rw [ih k (fun v hv => by obtain ⟨m,hm,hm'⟩ := hv;exact he ⟨m,by omega,hm'⟩)]

/-- Product law across actual disjoint coordinate subsets gives the
expected positive matrix product, not independence of adaptive paths. -/
theorem productKernelChain_expectation {ι α : Type*} [MeasurableSpace α]
    (μ : ι → Measure α) [∀ i,IsProbabilityMeasure (μ i)] (a : α)
    (s : Finset ℤ) (M : ℕ → ℤ → ℤ → (ι → α) → ℝ) (S : ℕ → Set ι)
    (hdis : ∀ n m,n≠m → Disjoint (S n) (S m))
    (hm : ∀ n i j,Measurable (M n i j))
    (hi : ∀ n i j,Integrable (M n i j) (Measure.infinitePi μ))
    (hr : ∀ n i j ω ω',EqOn ω ω' (S n) → M n i j ω=M n i j ω')
    (n : ℕ) (i j : ℤ) :
    Integrable (fun ω => kernelChain s (fun k i j => M k i j ω) n i j) (Measure.infinitePi μ) ∧
      (∫ ω,kernelChain s (fun k i j => M k i j ω) n i j ∂Measure.infinitePi μ) =
      kernelChain s (fun k i j => ∫ ω,M k i j ω ∂Measure.infinitePi μ) n i j := by
  let V := Measure.infinitePi μ
  induction n generalizing i with
  | zero => simp [kernelChain]
  | succ n ih =>
    let F (k : ℤ) (ω : ι → α) := kernelChain s (fun m i j => M m i j ω) n k j
    have hS : Disjoint (S n) {v | ∃ m<n,v∈S m} := by
      rw [Set.disjoint_left]
      intro v hv h
      obtain ⟨m,hm',hv'⟩ := h
      exact (Set.disjoint_left.mp (hdis n m (by omega))) hv hv'
    have hind (k : ℤ) : IndepFun (M n i k) (F k) V :=
      product_functions_independent μ a (S n) {v | ∃ m<n,v∈S m} hS _ _
        (hm n i k) (kernelChain_measurable s M hm n k j) (hr n i k)
        (fun ω ω' he => kernelChain_read s M S hr n k j ω ω' he)
    have hI (k : ℤ) : Integrable (fun ω => M n i k ω*F k ω) V :=
      (hind k).integrable_mul (hi n i k) (ih k).1
    constructor
    · exact integrable_finsetSum _ (fun k _ => hI k)
    · change (∫ ω,∑ k ∈ s,M n i k ω*F k ω ∂V)=_
      rw [integral_finsetSum _ (fun k _ => hI k)]
      simp only [kernelChain]
      apply Finset.sum_congr rfl
      intro k _
      rw [(hind k).integral_fun_mul_eq_mul_integral (hi n i k).aestronglyMeasurable (ih k).1.aestronglyMeasurable]
      rw [(ih k).2]

#print axioms productKernelChain_expectation
end KpzJumpAudit
