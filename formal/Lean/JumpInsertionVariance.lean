import JumpInsertionGain
noncomputable section
open MeasureTheory Set
namespace KpzJumpAudit

theorem varianceTriangle_centered_mean {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → ℝ)
    (hiX : Integrable X P) (hmean : (∫ ω,X ω ∂P)=0) (s : ℝ) :
    (∫ ω,varianceTriangle (X ω) s ∂P)=(∫ ω,max 0 (s+X ω) ∂P)-max 0 s := by
  have hpos : Integrable (fun ω => max 0 (s+X ω)) P := by
    have H : Integrable (fun ω => s+X ω) P := (integrable_const s).add hiX
    simpa only [max_comm] using H.pos_part
  unfold varianceTriangle
  by_cases hs : 0<s
  · simp only [ite_eq_left hs]
    rw [integral_sub (f:=fun ω => max 0 (s+X ω)-max 0 s) (g:=X) (hpos.sub (integrable_const _)) hiX,
      integral_sub (f:=fun ω => max 0 (s+X ω)) (g:=fun _ : Ω => max 0 s) hpos (integrable_const _),integral_const,hmean]
    simp
  · simp only [ite_eq_right hs,sub_zero]
    rw [integral_sub (f:=fun ω => max 0 (s+X ω)) (g:=fun _ : Ω => max 0 s) hpos (integrable_const _),integral_const]
    simp

/-- Exact moment step of (16.2) with centered X,Y and the fresh
vertex gain. The probability comparison (16.2) itself is still
an assumption, not claimed as proved by this lemma. -/
theorem variance_increase_of_insertion {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X Y U : Ω → ℝ)
    (hX : Measurable X) (hY : Measurable Y) (hU : Measurable U)
    (hiX : Integrable X P) (hiY : Integrable Y P)
    (hmeanX : (∫ ω,X ω ∂P)=0) (hmeanY : (∫ ω,Y ω ∂P)=0)
    (hX2 : Integrable (fun ω => X ω^2) P) (hY2 : Integrable (fun ω => Y ω^2) P)
    (hU2 : Integrable (fun ω => (max 0 (U ω))^2) P)
    (H : ∀ᵐ s : ℝ ∂volume, (∫ ω, insertionGain (U ω) (X ω) s ∂P)≤
       (∫ ω, max 0 (s+Y ω) ∂P)-(∫ ω, max 0 (s+X ω) ∂P)) :
    (∫ ω, (max 0 (U ω))^2 ∂P)≤(∫ ω, Y ω^2 ∂P)-(∫ ω, X ω^2 ∂P) := by
  apply variance_increase_of_triangle_comparison P X Y U hX hY hU hX2 hY2 hU2
  filter_upwards [H] with s hs
  rw [varianceTriangle_centered_mean P Y hiY hmeanY,varianceTriangle_centered_mean P X hiX hmeanX]
  linarith only [hs]

#print axioms variance_increase_of_insertion
end KpzJumpAudit
