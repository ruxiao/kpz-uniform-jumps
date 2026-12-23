import JumpSlopeSublevelGrowth

noncomputable section
open Classical MeasureTheory Set Topology LPP.Shape LPP.Landscape
namespace KpzJumpAudit.FiniteLPP

theorem deficitSet_compact (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : LPP.ConditionB μ)
    (d s : ℝ) : IsCompact (deficitSet μ d s) := by
  have he : deficitSet μ d s=Icc (0:ℝ) 1 ∩ (shapeDeficit μ d) ⁻¹' Iic s := rfl
  rw [he]
  exact isCompact_Icc.of_isClosed_subset
    ((deficit_continuousOn μ hμ d).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic)
    Set.inter_subset_left

/-- At any fixed supporting slope, the widths of sufficiently small
sublevels lie arbitrarily close to the width of the full contact set.
No contact uniqueness is required for this compactness argument. -/
theorem deficitWidth_contact_upper (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : LPP.ConditionB μ)
    (d ε : ℝ) (hε : 0<ε) :
    ∃ τ : ℝ,0<τ ∧ ∀ s : ℝ,0≤s→s<τ →
      deficitWidth μ d s≤deficitWidth μ d 0+2*ε := by
  let S := deficitSet μ d 0
  have hS : IsCompact S := deficitSet_compact μ hμ d 0
  obtain ⟨z,hz,hzero⟩ := deficit_contact μ hμ d
  have hne : S.Nonempty := ⟨z,hz,hzero.le⟩
  obtain ⟨l,hl⟩ := hS.exists_isLeast hne
  obtain ⟨r,hr⟩ := hS.exists_isGreatest hne
  have hlr : l≤r := hl.2 hr.1
  have hW : r-l≤deficitWidth μ d 0 := by
    have H := distance_le_deficitWidth μ d 0 r l hr.1 hl.1
    rwa [abs_of_nonneg (sub_nonneg.mpr hlr)] at H
  let E := Icc (0:ℝ) 1 ∩ (Iic (l-ε)∪Ici (r+ε))
  have hE : IsCompact E := isCompact_Icc.of_isClosed_subset
    (isClosed_Icc.inter (isClosed_Iic.union isClosed_Ici)) Set.inter_subset_left
  have hp (x : ℝ) (hx : x∈E) : 0<shapeDeficit μ d x := by
    have H := deficit_nonnegative μ hμ d x hx.1
    refine lt_of_le_of_ne H ?_
    intro he
    have hxS : x∈S := ⟨hx.1,he.symm.le⟩
    rcases hx.2 with h|h
    · have H := hl.2 hxS
      change x≤l-ε at h
      linarith
    · have H := hr.2 hxS
      change r+ε≤x at h
      linarith
  have hgap : ∃ τ : ℝ,0<τ ∧ ∀ x∈E,τ≤shapeDeficit μ d x := by
    by_cases he : E.Nonempty
    · obtain ⟨x,hx,hmin⟩ := hE.exists_isMinOn he ((deficit_continuousOn μ hμ d).mono Set.inter_subset_left)
      exact ⟨shapeDeficit μ d x,hp x hx,fun y hy=>isMinOn_iff.mp hmin y hy⟩
    · exact ⟨1,zero_lt_one,fun x hx=>(he ⟨x,hx⟩).elim⟩
  obtain ⟨τ,hτ,Hτ⟩ := hgap
  refine ⟨τ,hτ,?_⟩
  intro s hs hsmall
  have H (x : ℝ) (hx : x∈deficitSet μ d s) : l-ε≤x ∧ x≤r+ε := by
    constructor
    · by_contra! h
      have H := Hτ x ⟨hx.1,Or.inl h.le⟩
      linarith only [H,hx.2,hsmall]
    · by_contra! h
      have H := Hτ x ⟨hx.1,Or.inr h.le⟩
      linarith only [H,hx.2,hsmall]
  apply deficitWidth_le μ hμ d s _ hs
  intro x hx y hy
  have hx' := H x hx
  have hy' := H y hy
  rw [abs_le]
  constructor <;> linarith only [hx'.1,hx'.2,hy'.1,hy'.2,hW]

#print axioms deficitSet_compact
#print axioms deficitWidth_contact_upper
end KpzJumpAudit.FiniteLPP
