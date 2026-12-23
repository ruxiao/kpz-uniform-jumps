import JumpActualRectMeasure
import JumpPackingActualCount
import JumpDisjointHighMeasurable

noncomputable section
open Classical MeasureTheory Set LPP.Stationary
namespace KpzJumpAudit.FiniteLPP

/-- Eligibility is permitted to depend on the full environment.  The
two maxima use exactly the same disjointness relation on a fixed slab. -/
def jointPackingCount {N n u : ℕ} (F : Finset (SlabPath N n u))
    (E : SlabPath N n u → Set Environment) : Environment → ℕ :=
  packingMax F E slabPathDisjoint

theorem jointPackingCount_measurable {N n u : ℕ} (F : Finset (SlabPath N n u))
    (E : SlabPath N n u → Set Environment) (hE : ∀ j, MeasurableSet (E j)) :
    Measurable (jointPackingCount F E) :=
  packingMax_measurable F E hE slabPathDisjoint

/-- A single finite certificate, pulled back to the same infinite array,
dominates every eligible family off the exceptional event.  Neither
measurability of the exceptional event nor independence is needed. -/
theorem jointPackingCount_transfer {N n u : ℕ} (F : Finset (SlabPath N n u))
    (E : SlabPath N n u → Set Environment)
    (G : SlabPath N n u → Set (Site N → ℝᵒᵈ)) (hG : ∀ j, MeasurableSet (G j))
    (k : ℕ) (hk : 0 < k) (bad : Set Environment)
    (H : ∀ᵐ ω ∂LPP.iid LPP.uniformWeights, ω ∉ bad →
        ∀ j ∈ F, ω ∈ E j → actualRect N ω ∈ G j) :
    (LPP.iid LPP.uniformWeights).real {ω | k ≤ jointPackingCount F E ω} ≤
      (LPP.iid LPP.uniformWeights).real bad +
      (Measure.infinitePi (fun _ : Site N => (LPP.uniformWeights : Measure ℝᵒᵈ))).real
        {w | k ≤ slabPackingCount F G w} := by
  let μ := LPP.iid LPP.uniformWeights
  let ν := Measure.infinitePi (fun _ : Site N => (LPP.uniformWeights : Measure ℝᵒᵈ))
  let A := {w | k ≤ slabPackingCount F G w}
  have hm : MeasurableSet A := measurableSet_le measurable_const
    (slabPackingCount_measurable F G hG)
  have hpre : μ.real (actualRect N ⁻¹' A) = ν.real A :=
    congrArg ENNReal.toReal ((actualRect_preserving N LPP.uniformWeights).measure_preimage
      hm.nullMeasurableSet)
  have sub : {ω | k ≤ jointPackingCount F E ω} ≤ᵐ[μ] bad ∪ (actualRect N ⁻¹' A) := by
    filter_upwards [H] with ω h hω
    by_cases hb : ω ∈ bad
    · exact Or.inl hb
    obtain ⟨S,hS,hkS,hEv,hDis⟩ :=
      (packingMax_threshold F E slabPathDisjoint ω k hk).mp hω
    exact Or.inr ((packingMax_threshold F G slabPathDisjoint (actualRect N ω) k hk).mpr
      ⟨S,hS,hkS,(fun j hj => h hb j (hS hj) (hEv j hj)),hDis⟩)
  refine (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae sub)).trans ?_
  exact (measureReal_union_le (μ := μ) bad (actualRect N ⁻¹' A)).trans (by rw [hpre]; exact le_rfl)

/-- The deterministic corridor and lower score define the measurable
finite certificate used in the disjoint occurrence estimate. -/
def rectAdmissible {N n u : ℕ} (b d v h lo hi : ℝ) (j : SlabPath N n u) :
    Set (Site N → ℝᵒᵈ) :=
  {w | h ≤ prefixScore (Seg.env j.val.1 w) b d j.val.2 (Seg.len j.val.1) ∧
    ∀ t ≤ n, let x := (Seg.startPos j.val.1 + (vertex j.val.2 t).2.val : ℕ);
              lo ≤ (x:ℝ) - v * ((u:ℝ)+t) ∧ (x:ℝ) - v * ((u:ℝ)+t) ≤ hi}

theorem rectAdmissible_measurable {N n u : ℕ} (b d v h lo hi : ℝ) (j : SlabPath N n u) :
    MeasurableSet (rectAdmissible b d v h lo hi j) := by
  let P := ∀ t ≤ n, let x := (Seg.startPos j.val.1 + (vertex j.val.2 t).2.val : ℕ);
                    lo ≤ (x:ℝ) - v * ((u:ℝ)+t) ∧ (x:ℝ) - v * ((u:ℝ)+t) ≤ hi
  change MeasurableSet {w | h ≤ prefixScore (Seg.env j.val.1 w) b d j.val.2
    (Seg.len j.val.1) ∧ P}
  by_cases hp : P
  · simp only [hp, and_true]
    exact measurableSet_le measurable_const (pathScore_measurable j.val.1 j.val.2 b d)
  · simp [hp]

#print axioms jointPackingCount_measurable
#print axioms jointPackingCount_transfer
#print axioms rectAdmissible_measurable
end KpzJumpAudit.FiniteLPP

