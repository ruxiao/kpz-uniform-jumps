import JumpPathKernel
import JumpKernelLocal

noncomputable section
open MeasureTheory Set ProbabilityTheory LPP.Shape
namespace KpzJumpAudit.FiniteLPP

theorem actualMatrix_measurable (N T : ℕ) (W c s b d θ A : ℝ) (n : ℕ) (i j : ℤ) :
    Measurable (actualMatrix N T W c s b d θ A n i j) := binWeight_measurable ..

theorem actualMatrix_integrable (N T : ℕ) (W c s b d θ A : ℝ)
    (μ : Measure ℝᵒᵈ) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ w ∂μ,0≤OrderDual.ofDual w ∧ OrderDual.ofDual w≤1)
    (hθ : 0≤θ) (hA : 0<A) (n : ℕ) (i j : ℤ) :
    Integrable (actualMatrix N T W c s b d θ A n i j) (Measure.infinitePi (fun _ : Site N => μ)) :=
  binWeight_integrable _ _ _ _ _ _ μ hθ hA hμ

theorem actualMatrix_read (N T : ℕ) (W c s b d θ A : ℝ) (n : ℕ) (i j : ℤ)
    (ω ω' : Site N → ℝᵒᵈ) (he : EqOn ω ω' {v | n*T<layer v ∧ layer v≤n*T+T}) :
    actualMatrix N T W c s b d θ A n i j ω=actualMatrix N T W c s b d θ A n i j ω' :=
  timedBin_read N (n*T) T W c (s+(n:ℝ)*c) j i b d θ A ω ω' he

theorem slabs_disjoint (N T : ℕ) (n m : ℕ) (hne : n≠m) :
    Disjoint ({v : Site N | n*T<layer v ∧ layer v≤n*T+T})
      ({v | m*T<layer v ∧ layer v≤m*T+T}) := by
  rw [Set.disjoint_left]
  intro v hv hw
  change n*T<layer v ∧ layer v≤n*T+T at hv
  change m*T<layer v ∧ layer v≤m*T+T at hw
  rcases lt_or_gt_of_ne hne with h|h
  · have hh := Nat.mul_le_mul_right T (show n+1≤m by omega)
    rw [Nat.add_mul,one_mul] at hh;omega
  · have hh := Nat.mul_le_mul_right T (show m+1≤n by omega)
    rw [Nat.add_mul,one_mul] at hh;omega

theorem actualMatrix_moment_translate (N T : ℕ) (W c s b d θ A : ℝ)
    (μ : Measure ℝᵒᵈ) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ w ∂μ,0≤OrderDual.ofDual w ∧ OrderDual.ofDual w≤1)
    (hθ : 0≤θ) (hA : 0<A) (n : ℕ) (i j : ℤ) (hn : n*T≤N) :
    (∫ ω,actualMatrix N T W c s b d θ A n i j ω ∂Measure.infinitePi (fun _ : Site N => μ))≤
      ∫ ω,binWeight (N-n*T) (fullBinPair T W c (s+(n:ℝ)*c) j i) b d θ A ω
        ∂Measure.infinitePi (fun _ : Site (N-n*T) => μ) := by
  let X (ω : Site N → ℝᵒᵈ) (v : Site (N-n*T)) :=
    ω (translateSite N (n*T) 0 (N-n*T) (by omega) (by omega) v)
  let F := binWeight (N-n*T) (fullBinPair T W c (s+(n:ℝ)*c) j i) b d θ A
  let V := Measure.infinitePi (fun _ : Site N => μ)
  let V' := Measure.infinitePi (fun _ : Site (N-n*T) => μ)
  have hX : MeasurePreserving X V V' := translated_law μ N (n*T) 0 (N-n*T) (by omega) (by omega)
  have hF : Integrable F V' := binWeight_integrable _ _ _ _ _ _ μ hθ hA hμ
  have hi : Integrable (fun ω => F (X ω)) V := hX.integrable_comp_of_integrable hF
  have h := integral_mono (actualMatrix_integrable N T W c s b d θ A μ hμ hθ hA n i j) hi
    (timedBin_translate N (n*T) T hn W c (s+(n:ℝ)*c) j i b d θ A)
  have hmap := integral_map_of_stronglyMeasurable (μ := V) hX.measurable
    (binWeight_measurable (N-n*T) (fullBinPair T W c (s+(n:ℝ)*c) j i) b d θ A).stronglyMeasurable
  rw [hX.map_eq] at hmap
  exact h.trans_eq hmap.symm

theorem actualKernel_expectation (N T : ℕ) (W c s b d θ A : ℝ)
    (μ : Measure ℝᵒᵈ) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ w ∂μ,0≤OrderDual.ofDual w ∧ OrderDual.ofDual w≤1)
    (hθ : 0≤θ) (hA : 0<A) (B : Finset ℤ) (m : ℕ) (i j : ℤ) :
    Integrable (fun ω => kernelChain B (fun n i j => actualMatrix N T W c s b d θ A n i j ω) m i j)
      (Measure.infinitePi (fun _ : Site N => μ)) ∧
      (∫ ω,kernelChain B (fun n i j => actualMatrix N T W c s b d θ A n i j ω) m i j
        ∂Measure.infinitePi (fun _ : Site N => μ)) =
      kernelChain B (fun n i j => ∫ ω,actualMatrix N T W c s b d θ A n i j ω
        ∂Measure.infinitePi (fun _ : Site N => μ)) m i j :=
  productKernelChain_expectation (fun _ : Site N => μ) 0 B
    (actualMatrix N T W c s b d θ A) (fun n => {v | n*T<layer v ∧ layer v≤n*T+T})
    (slabs_disjoint N T) (actualMatrix_measurable N T W c s b d θ A)
    (actualMatrix_integrable N T W c s b d θ A μ hμ hθ hA)
    (actualMatrix_read N T W c s b d θ A) m i j

#print axioms actualMatrix_moment_translate
#print axioms actualKernel_expectation
end KpzJumpAudit.FiniteLPP
