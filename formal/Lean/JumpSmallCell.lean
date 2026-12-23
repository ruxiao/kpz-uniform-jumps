import JumpCellNumeric

noncomputable section
open MeasureTheory Set LPP.Shape
namespace KpzJumpAudit.FiniteLPP

def cellGeometry (N T l q : ℕ) (μ : Measure ℝᵒᵈ) (b d K : ℝ) (a : Segment N) : Prop :=
  let W := timeWidth T μ b d K
  let v := (preferredPos T μ b d:ℝ)/T
  Seg.endTime a≤T ∧ T≤Seg.startPos a ∧ Seg.startPos a+T≤N ∧
    (l:ℝ)+2*W≤movingStart v a ∧ movingStart v a≤(l:ℝ)+2*W+8*q*W

def cellEvent (N T l q : ℕ) (μ : Measure ℝᵒᵈ) (b d K η : ℝ) : Set (Site N → ℝᵒᵈ) :=
  let A := timeScale T μ b d
  let W := timeWidth T μ b d K
  let v := (preferredPos T μ b d:ℝ)/T
  let P := cellGeometry N T l q μ b d K
  segEvent N P b d (η*A) ∪
    (segEvent N (fun a => P a ∧ 8*(q:ℝ)*W≤movingDisp v a) b d (-(η*A)) ∪
     segEvent N (fun a => P a ∧ movingDisp v a≤ -(8*(q:ℝ)*W)) b d (-(η*A)))

theorem cellEvent_measurable (N T l q : ℕ) (μ : Measure ℝᵒᵈ) (b d K η : ℝ) :
    MeasurableSet (cellEvent N T l q μ b d K η) :=
  (segEvent_measurable N _ b d _).union ((segEvent_measurable N _ b d _).union (segEvent_measurable N _ b d _))

theorem cellEvent_lower (N T l q : ℕ) (μ : Measure ℝᵒᵈ) (b d K η : ℝ) :
    IsLowerSet (cellEvent N T l q μ b d K η) := by
  intro x y hxy hy
  rcases hy with h | h | h
  · exact Or.inl (segEvent_lower _ b d _ hxy h)
  · exact Or.inr (Or.inl (segEvent_lower _ b d _ hxy h))
  · exact Or.inr (Or.inr (segEvent_lower _ b d _ hxy h))

/-- For the actual ConditionB law, choose one set of constants for
every duration T and every padded cell in the moving frame. The cell
test probability can be made smaller than any prescribed ε. This is
the entire small-cell probability step, not a conditional assertion
about the existence of a suitable test. -/
theorem conditionB_small_cell (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : LPP.ConditionB μ)
    (d ε : ℝ) (hε : 0<ε) :
    ∃ r : ℕ, 10≤r ∧
      let b := LPP.Landscape.intercept (simplex μ) d
      let K := (r:ℝ)^4
      let η := (r:ℝ)^5
      ∀ N T l : ℕ, 0<T →
        l+T+16*(r^2*timeWidth T (μ : Measure ℝᵒᵈ) b d K)≤N →
        (Measure.infinitePi (fun _ : Site N => (μ : Measure ℝᵒᵈ))).real
          (cellEvent N T l (r^2) (μ : Measure ℝᵒᵈ) b d K η)<ε := by
  let hd : IsProbabilityMeasure (μ : Measure ℝᵒᵈ) := inferInstanceAs (IsProbabilityMeasure μ)
  let b := LPP.Landscape.intercept (simplex μ) d
  let C := Real.exp (1/2)*4*(23+|b|+|d|)
  have hC : 0≤C := by unfold C;positivity
  obtain ⟨r,hr,hsmall,hK,hη,hz⟩ := cell_parameters_small C ε hC hε
  refine ⟨r,hr,?_⟩
  dsimp only
  intro N T l hT hN
  have hq : 2≤r^2 := by
    have h := Nat.pow_le_pow_left hr 2
    norm_num at h
    omega
  have hp := conditionB_cellTest_bound N T l (r^2) hT hq μ hμ d ((r:ℝ)^4) ((r:ℝ)^5) hK hη hz hN
  have hn := cell_bound_numeric (r:ℝ) C (by exact_mod_cast hr) hC
  change (Measure.infinitePi (fun _ : Site N => (μ : Measure ℝᵒᵈ))).real
    (cellEvent N T l (r^2) (μ : Measure ℝᵒᵈ) b d ((r:ℝ)^4) ((r:ℝ)^5)) < ε
  refine hp.trans_lt ?_
  push_cast
  exact hn.trans_lt hsmall

#print axioms conditionB_small_cell
end KpzJumpAudit.FiniteLPP
