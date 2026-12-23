module

public import LPP.LowerTail.MedianCrossing
public import LPP.LowerTail.Short

/-! # Tests in disjoint slabs for (3.18), pp. 43–44 -/

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace LPP.LowerTail

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {m : ℤ} {ω η : Site → ℝ}

def freeHigh (p q : ℝ) (hm : 0 < m) (Z : ℝ) : Set (Site → ℝ) :=
  {ω | Z < freeScore p q hm ω}

def slabTest (p q : ℝ) (hm : 0 < m) (N : ℕ) (Z : ℝ) (d : Site) : Set (Site → ℝ) :=
  {ω | Z < freeStartMax p q hm N (translate d ω)}

theorem measurableSet_freeHigh (p q : ℝ) (hm : 0 < m) (Z : ℝ) :
    MeasurableSet (freeHigh p q hm Z) :=
  measurableSet_lt measurable_const (measurable_freeScore p q hm)

theorem measurableSet_slabTest (p q : ℝ) (hm : 0 < m) (N : ℕ) (Z : ℝ) (d : Site) :
    MeasurableSet (slabTest p q hm N Z d) :=
  measurableSet_lt measurable_const ((measurable_freeStartMax p q hm N).comp
    (Measurable.of_eval fun v => measurable_pi_apply (v + d)))

theorem freeScore_congr_rows (p q : ℝ) (hm : 0 < m)
    (he : ∀ v : Site, 0 ≤ v.2 → v.2 < m → ω v = η v) :
    freeScore p q hm ω = freeScore p q hm η := by
  have hw (n : ℕ) : windowValue ω p q hm n = windowValue η p q hm n := by
    unfold windowValue
    exact Finset.sup'_congr _ rfl fun i _ => endpointValue_congr_rows p q hm _ he
  simp only [freeScore, gain, hw]

theorem slabTest_congr_rows (p q : ℝ) (hm : 0 < m) (N : ℕ) (Z : ℝ) (d : Site)
    (he : ∀ v : Site, d.2 ≤ v.2 → v.2 < d.2 + m → ω v = η v) :
    ω ∈ slabTest p q hm N Z d ↔ η ∈ slabTest p q hm N Z d := by
  have hs : freeStartMax p q hm N (translate d ω) = freeStartMax p q hm N (translate d η) := by
    unfold freeStartMax
    refine Finset.sup'_congr _ rfl fun i _ => freeScore_congr_rows p q hm ?_
    intro v h₁ h₂
    refine he (v + ((i.val : ℤ),0) + d) ?_ ?_ <;> simp <;> omega
  simp only [slabTest, mem_ofPred_eq, hs]

theorem slabTest_law (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (p q : ℝ) (hm : 0 < m) (N : ℕ) (Z : ℝ) (d : Site) :
    (iid μ).real (slabTest p q hm N Z d) =
      (iid μ).real {ω | Z < freeStartMax p q hm N ω} := by
  have ht := iid_translate μ d
  change (iid μ).real (translate d ⁻¹' {ω | Z < freeStartMax p q hm N ω}) = _
  rw [← map_measureReal_apply ht.measurable
    (measurableSet_lt measurable_const (measurable_freeStartMax p q hm N)), ht.map_eq]

end LPP.LowerTail
