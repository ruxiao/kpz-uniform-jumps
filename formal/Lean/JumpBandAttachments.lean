import JumpWidth
import JumpSecant
import JumpStripStart

noncomputable section
open MeasureTheory Set
namespace KpzJumpAudit.FiniteLPP

theorem timeBand_eq_interval (n : ℕ) (μ : Measure ℝᵒᵈ) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ w ∂μ,0≤OrderDual.ofDual w ∧ OrderDual.ofDual w≤1)
    (b d K : ℝ) (hK : 1≤K) :
    ∃ l r : ℕ, l≤r ∧ r≤n ∧ timeBand n μ b d K=Finset.Icc l r ∧
      timeWidth n μ b d K=r-l+1 := by
  classical
  let B := timeBand n μ b d K
  have hpos := timeWidth_pos n μ hμ b d K hK
  have hne : B.Nonempty := Finset.card_pos.mp (by exact hpos)
  let l := B.min' hne
  let r := B.max' hne
  have hl : l∈B := Finset.min'_mem B hne
  have hr : r∈B := Finset.max'_mem B hne
  have hlr : l≤r := Finset.min'_le B _ hr
  have hrn : r≤n := ((mem_timeBand_iff n μ b d K r).mp hr).1
  have hEq : B=Finset.Icc l r := by
    ext j
    rw [Finset.mem_Icc]
    constructor
    · intro hj
      exact ⟨Finset.min'_le B j hj,Finset.le_max' B j hj⟩
    · rintro ⟨h₁,h₂⟩
      exact timeBand_interval n μ hμ b d K h₁ h₂ hl hr
  refine ⟨l,r,hlr,hrn,hEq,?_⟩
  change B.card=r-l+1
  rw [hEq,Nat.card_Icc]
  omega

/-- A whole interval of width W_u can attach to a fixed external source
and a fixed external sink by displacements belonging to D_u. -/
theorem timeBand_attach_intervals (u : ℕ) (μ : Measure ℝᵒᵈ) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ w ∂μ,0≤OrderDual.ofDual w ∧ OrderDual.ofDual w≤1)
    (b d K : ℝ) (hK : 1≤K) (i₀ j₀ : ℕ) (hi : u ≤ i₀) :
    ∃ a b' : ℕ, a ≤ i₀ ∧ j₀ ≤ b' ∧
      (∀ x, i₀ ≤ x → x < i₀+timeWidth u μ b d K → x-a∈timeBand u μ b d K) ∧
      (∀ y, j₀ ≤ y → y < j₀+timeWidth u μ b d K → b'-y∈timeBand u μ b d K) := by
  obtain ⟨l,r,hlr,hru,hB,hW⟩ := timeBand_eq_interval u μ hμ b d K hK
  refine ⟨i₀-l,j₀+r,by omega,by omega,?_ ,?_⟩
  · intro x hx hx'
    rw [hB,Finset.mem_Icc]
    rw [hW] at hx'
    omega
  · intro y hy hy'
    rw [hB,Finset.mem_Icc]
    rw [hW] at hy'
    omega

#print axioms timeBand_attach_intervals
end KpzJumpAudit.FiniteLPP
