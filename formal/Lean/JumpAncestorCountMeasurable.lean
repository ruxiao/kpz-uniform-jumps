import JumpAncestorWinnerMeasurable
import JumpAncestorOrder
import JumpAncestorCountDef

noncomputable section
open Classical MeasureTheory Set
namespace KpzJumpAudit.FiniteLPP

variable {Ω : Type*} [MeasurableSpace Ω]

theorem winnerOrigin_measurable {N : ℕ} (Z : Ω→ℕ→ℝ) (ω : Ω→Site N→ℝᵒᵈ)
    (b d : ℝ) (hZ : ∀ x,Measurable (fun s=>Z s x))
    (hω : ∀ v,Measurable (fun s=>ω s v)) (n x : ℕ) :
    Measurable (fun s=>winnerOrigin (Z s) (ω s) b d n x) :=
  winnerPosition_measurable Z ω b d hZ hω n x 0

/-- Exact measurable count of actual distinct ancestors, via the
finite adjacent-change identity for the tie-broken monotone map. -/
theorem ancestorCount_measurable {N : ℕ} (Z : Ω→ℕ→ℝ) (ω : Ω→Site N→ℝᵒᵈ)
    (b d : ℝ) (hZ : ∀ x,Measurable (fun s=>Z s x))
    (hω : ∀ v,Measurable (fun s=>ω s v)) (n x w : ℕ) :
    Measurable (fun s=>ancestorCount (Z s) (ω s) b d n x w) := by
  have he : (fun s=>ancestorCount (Z s) (ω s) b d n x w) =
      (fun s=>1+∑ j∈Finset.range w,if winnerOrigin (Z s) (ω s) b d n (x+j)≠
        winnerOrigin (Z s) (ω s) b d n (x+j+1) then 1 else 0) := by
    funext s
    exact monotone_image_count _ (layerAncestor_mono (Z s) (rectWeight (ω s)) b d n) x w
  rw [he]
  apply Measurable.const_add
  apply Finset.measurable_sum
  intro j hj
  apply Measurable.ite _ measurable_const measurable_const
  exact (measurableSet_eq_fun (winnerOrigin_measurable Z ω b d hZ hω n (x+j))
    (winnerOrigin_measurable Z ω b d hZ hω n (x+j+1))).compl

#print axioms ancestorCount_measurable
end KpzJumpAudit.FiniteLPP
