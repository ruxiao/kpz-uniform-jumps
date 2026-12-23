import JumpPackedTail

noncomputable section
open MeasureTheory Set LPP.Disjoint
namespace KpzJumpAudit.FiniteLPP

theorem cellEvent_arrivals {N : ℕ} (T l q : ℕ) (μ : Measure ℝᵒᵈ) (b d K η : ℝ)
    (x : Site N → ℝᵒᵈ) (a : Segment N)
    (ha : cellGeometry N T l q μ b d K a)
    (hs : let A := timeScale T μ b d
      let W := timeWidth T μ b d K
      let v := (preferredPos T μ b d:ℝ)/T
      η*A≤Seg.score a x b d ∨
      ((8*(q:ℝ)*W≤movingDisp v a ∨ movingDisp v a≤ -(8*(q:ℝ)*W)) ∧ -(η*A)≤Seg.score a x b d)) :
    ∃ S : Finset (Site N), Witness (cellEvent N T l q μ b d K η) x S ∧
      ∀ v∈S,Seg.startTime a<layer v ∧ layer v≤Seg.endTime a := by
  let A := timeScale T μ b d
  let W := timeWidth T μ b d K
  let v := (preferredPos T μ b d:ℝ)/T
  let P := cellGeometry N T l q μ b d K
  let Pr (a : Segment N) := P a ∧ 8*(q:ℝ)*W≤movingDisp v a
  let Pl (a : Segment N) := P a ∧ movingDisp v a≤ -(8*(q:ℝ)*W)
  dsimp only at hs
  rcases hs with h | ⟨h | h,hscore⟩
  · obtain ⟨S,hS,ht⟩ := segEvent_arrival_certificate P b d (η*A) x a ha h
    exact ⟨S,Witness.mono hS (fun _ hx => Or.inl hx),ht⟩
  · obtain ⟨S,hS,ht⟩ := segEvent_arrival_certificate Pr b d (-(η*A)) x a ⟨ha,h⟩ hscore
    exact ⟨S,Witness.mono hS (fun _ hx => Or.inr (Or.inl hx)),ht⟩
  · obtain ⟨S,hS,ht⟩ := segEvent_arrival_certificate Pl b d (-(η*A)) x a ⟨ha,h⟩ hscore
    exact ⟨S,Witness.mono hS (fun _ hx => Or.inr (Or.inr hx)),ht⟩

def cellOffset (q W : ℕ) (z : ℤ) : ℤ := z*(8*q*W:ℕ)-2*W

def cellValid (N T q W : ℕ) (z : ℤ) : Prop :=
  0≤cellOffset q W z ∧ (cellOffset q W z).toNat+T+16*(q*W)≤N

noncomputable def indexedCellEvent (N T q : ℕ) (μ : Measure ℝᵒᵈ) (b d K η : ℝ) (z : ℤ) :
    Set (Site N → ℝᵒᵈ) := by
  classical
  let W := timeWidth T μ b d K
  exact if cellValid N T q W z then cellEvent N T (cellOffset q W z).toNat q μ b d K η else ∅

theorem indexedCell_lower (N T q : ℕ) (μ : Measure ℝᵒᵈ) (b d K η : ℝ) (z : ℤ) :
    IsLowerSet (indexedCellEvent N T q μ b d K η z) := by
  classical
  unfold indexedCellEvent
  dsimp only
  split
  · exact cellEvent_lower N T _ q μ b d K η
  · exact isLowerSet_empty

theorem indexedCell_measurable (N T q : ℕ) (μ : Measure ℝᵒᵈ) (b d K η : ℝ) (z : ℤ) :
    MeasurableSet (indexedCellEvent N T q μ b d K η z) := by
  classical
  unfold indexedCellEvent
  dsimp only
  split
  · exact cellEvent_measurable N T _ q μ b d K η
  · exact MeasurableSet.empty

/-- The integer cell code actually contains each moving coordinate.
The offset is chosen so the lower edge of the cell is z*8qW. -/
theorem cellIndex_mem_geometry (q W : ℕ) (h : 0<q*W) (X : ℝ)
    (hv : 0≤cellOffset q W (cellIndex (8*(q:ℝ)*W) X)) :
    let z := cellIndex (8*(q:ℝ)*W) X
    let l := (cellOffset q W z).toNat
    (l:ℝ)+2*W≤X ∧ X≤(l:ℝ)+2*W+8*q*W := by
  let R := 8*(q:ℝ)*W
  let z := cellIndex R X
  let l := (cellOffset q W z).toNat
  have hR : 0<R := by
    have hh : (0:ℝ)<(q:ℝ)*W := by exact_mod_cast h
    unfold R
    nlinarith only [hh]
  have h0 := Int.floor_le (X/R)
  have h1 := Int.lt_floor_add_one (X/R)
  change (z:ℝ)≤X/R at h0
  change X/R<(z:ℝ)+1 at h1
  have h2 := (le_div_iff₀ hR).mp h0
  have h3 := (div_lt_iff₀ hR).mp h1
  have he : (l:ℝ)+2*W=(z:ℝ)*R := by
    have he' : (l:ℤ)=cellOffset q W z := Int.toNat_of_nonneg hv
    have he'' : (l:ℝ)=(z:ℝ)*(8*(q:ℝ)*W)-2*W := by exact_mod_cast (show (l:ℤ)=z*(8*q*W:ℕ)-2*W from he')
    unfold R
    linarith only [he'']
  change (l:ℝ)+2*W≤X ∧ X≤(l:ℝ)+2*W+R
  rw [he]
  exact ⟨h2,by linarith only [h3]⟩

open LPP.Shape
/-- From the already verified small-cell theorem obtain a globally
indexed family of real events; invalid or unreachable cells are
empty, so the BK counting bound applies to every integer index. -/
theorem indexedCell_family (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : LPP.ConditionB μ)
    (d ε : ℝ) (hε : 0<ε) :
    ∃ r : ℕ, 10≤r ∧
      let b := LPP.Landscape.intercept (simplex μ) d
      let K := (r:ℝ)^4
      let η := (r:ℝ)^5
      ∀ N T : ℕ, 0<T → ∀ z : ℤ,
      (Measure.infinitePi (fun _ : Site N => (μ : Measure ℝᵒᵈ))).real
        (indexedCellEvent N T (r^2) (μ : Measure ℝᵒᵈ) b d K η z)≤ε := by
  obtain ⟨r,hr,hbound⟩ := conditionB_small_cell μ hμ d ε hε
  refine ⟨r,hr,?_⟩
  dsimp only at hbound ⊢
  intro N T hT z
  unfold indexedCellEvent
  dsimp only
  split
  · rename_i h
    exact (hbound N T _ hT h.2).le
  · change (Measure.infinitePi (fun _ : Site N => (μ : Measure ℝᵒᵈ))).real (∅ : Set (Site N → ℝᵒᵈ))≤ε
    exact (measureReal_empty (μ := Measure.infinitePi (fun _ : Site N => (μ : Measure ℝᵒᵈ)))).le.trans hε.le

#print axioms indexedCell_family
#print axioms cellEvent_arrivals
end KpzJumpAudit.FiniteLPP
