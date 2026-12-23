import JumpBoundedGridExpectations
import JumpNestedFiniteImage

noncomputable section
open Classical MeasureTheory Filter Set Topology
open scoped ENNReal
namespace KpzJumpAudit

/-- Conditional local finiteness from the count estimates on a nested
grid. Right-limit identification is the only continuum input; the
finite expectation estimate must still come from the packing theorem. -/
theorem nested_grid_local_finite {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (V : ℕ→Ω→Set ℝ) (X : ℕ→Ω→ℕ) (hm : ∀ n,Measurable (X n))
    (hmono : ∀ ω,Monotone (fun n=>V n ω))
    (hcount : ∀ n ω,(V n ω).encard=(X n ω:ℕ∞))
    (C : ℝ≥0∞) (hC : C≠∞)
    (hE : ∀ n,∫⁻ ω,(X n ω:ℝ≥0∞) ∂μ≤ C) :
    ∀ᵐ ω ∂μ,∃ S : Set ℝ,S.Finite ∧ (∀ n,V n ω⊆S) ∧
      ∀ g : ℕ→ℝ,∀ x : ℝ,(∀ n,g n∈⋃ m,V m ω)→
        Tendsto g atTop (𝓝 x)→x∈S := by
  have ho : ∀ n m,n≤ m→∀ ω,X n ω≤ X m ω := by
    intro n m h ω
    have hh := encard_le_encard (hmono ω h)
    rw [hcount,hcount] at hh
    exact_mod_cast hh
  filter_upwards [bounded_grid_expectations μ X hm ho C hC hE] with ω hω
  obtain ⟨K,hK⟩ := hω
  let S := ⋃ n,V n ω
  have hEnc : S.encard≤ K := nested_bounded_union (fun n=>V n ω) (hmono ω) K
    (fun n=>by rw [hcount];exact_mod_cast hK n)
  refine ⟨S,finite_of_encard_le_coe hEnc,fun n=>subset_iUnion (fun n=>V n ω) n,?_⟩
  intro g x hg hx
  exact (finite_of_encard_le_coe hEnc).isClosed.mem_of_tendsto hx (Eventually.of_forall hg)

#print axioms nested_grid_local_finite
end KpzJumpAudit
