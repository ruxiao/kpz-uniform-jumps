module

public import LPP.Disjoint.PathsProduct

/-!
# Nonnegative factors with finite witnesses, pp. 46–47

The value may be unbounded and a countable family may have an infinite
supremum. Bundling two factors multiplies their values and takes the union
of their supports. The family of admissible pairs enforces disjointness.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set LPP.Disjoint
open scoped ENNReal

namespace LPP.Tube

/-- The finitely many sites determine the entire value of a factor. -/
structure Factor where
  sites : Finset Site
  value : (Site → ℝ) → ℝ≥0∞
  measurable : Measurable value
  mono : Monotone value
  congr : ∀ ⦃ω η⦄, (∀ v ∈ sites, ω v = η v) → value ω = value η

namespace Factor

def unit : Factor where
  sites := ∅
  value := fun _ => 1
  measurable := measurable_const
  mono := monotone_const
  congr := fun _ _ _ => rfl

def combine (a b : Factor) : Factor where
  sites := a.sites ∪ b.sites
  value := fun ω => a.value ω * b.value ω
  measurable := a.measurable.mul b.measurable
  mono := fun _ _ h => mul_le_mul' (a.mono h) (b.mono h)
  congr := fun _ _ h => congrArg₂ (· * ·)
    (a.congr (fun v hv => h v (Finset.mem_union_left _ hv)))
    (b.congr (fun v hv => h v (Finset.mem_union_right _ hv)))

/-- A positive threshold strictly below the value, as an increasing event. -/
def cut (a : Factor) (x : ℝ) : PathTest where
  sites := a.sites
  event := {ω | 0 < x ∧ ENNReal.ofReal x < a.value ω}
  upper := fun _ _ h hw => ⟨hw.1, hw.2.trans_le (a.mono h)⟩
  measurable := by
    by_cases h : 0 < x
    · simp only [h, true_and]
      exact measurableSet_lt measurable_const a.measurable
    · simp [h]
  certifies := by
    intro ω hw η h
    exact ⟨hw.1, (a.congr h).symm ▸ hw.2⟩

end Factor

/-- Countably many alternatives for a single factor. -/
structure FactorFamily where
  factors : Set Factor
  countable : factors.Countable

namespace FactorFamily

instance (A : FactorFamily) : Countable A.factors := A.countable.to_subtype

def ofIndexed {ι : Type*} [Countable ι] (F : ι → Factor) : FactorFamily :=
  ⟨range F, countable_range _⟩

def optional (A : FactorFamily) : FactorFamily :=
  ⟨insert Factor.unit A.factors, A.countable.insert _⟩

def pair (A B : FactorFamily) : FactorFamily where
  factors := {c | ∃ a ∈ A.factors, ∃ b ∈ B.factors, Disjoint a.sites b.sites ∧ c = a.combine b}
  countable := by
    refine ((A.countable.prod B.countable).image
      (fun z : Factor × Factor => z.1.combine z.2)).mono ?_
    rintro _ ⟨a, ha, b, hb, -, rfl⟩
    exact ⟨(a,b), ⟨ha,hb⟩, rfl⟩

/-- Zero for an empty family. -/
def peak (A : FactorFamily) (ω : Site → ℝ) : ℝ≥0∞ := ⨆ a : A.factors, a.val.value ω

theorem measurable_peak (A : FactorFamily) : Measurable A.peak :=
  Measurable.iSup (fun a : A.factors => a.val.measurable)

theorem value_le_peak {A : FactorFamily} {a : Factor} (h : a ∈ A.factors) (ω : Site → ℝ) :
    a.value ω ≤ A.peak ω :=
  le_iSup (fun b : A.factors => b.val.value ω) ⟨a,h⟩

theorem peak_le {A : FactorFamily} {ω : Site → ℝ} {x : ℝ≥0∞}
    (h : ∀ a ∈ A.factors, a.value ω ≤ x) : A.peak ω ≤ x :=
  iSup_le fun a => h a.val a.property

theorem peak_optional (A : FactorFamily) (ω : Site → ℝ) :
    A.optional.peak ω = max 1 (A.peak ω) := by
  apply le_antisymm
  · refine peak_le ?_
    rintro a (rfl | ha)
    · exact le_max_left _ _
    · exact (value_le_peak ha ω).trans (le_max_right _ _)
  · exact max_le (value_le_peak (A := A.optional) (a := Factor.unit) (Or.inl rfl) ω)
      (peak_le fun a ha => value_le_peak (A := A.optional) (a := a) (Or.inr ha) ω)

def mean (A : FactorFamily) (μ : Measure ℝ) [IsProbabilityMeasure μ] : ℝ≥0∞ :=
  ∫⁻ ω, A.peak ω ∂iid μ

def cut (A : FactorFamily) (x : ℝ) : PathFamily :=
  PathFamily.ofIndexed (fun a : A.factors => a.val.cut x)

theorem mem_cut (A : FactorFamily) (x : ℝ) (ω : Site → ℝ) :
    ω ∈ (A.cut x).event ↔ 0 < x ∧ ENNReal.ofReal x < A.peak ω := by
  rw [cut, PathFamily.mem_event_ofIndexed, peak, lt_iSup_iff]
  exact ⟨fun ⟨a,ha⟩ => ⟨ha.1, a, ha.2⟩, fun ⟨hx,a,ha⟩ => ⟨a, hx, ha⟩⟩

theorem mem_pair_cut (A B : FactorFamily) (x y : ℝ) (ω : Site → ℝ) :
    ω ∈ ((A.cut x).pair (B.cut y)).event ↔
      ∃ a : A.factors, ∃ b : B.factors, Disjoint a.val.sites b.val.sites ∧
        (0 < x ∧ ENNReal.ofReal x < a.val.value ω) ∧
        (0 < y ∧ ENNReal.ofReal y < b.val.value ω) := by
  rw [PathFamily.mem_pair_event]
  constructor
  · rintro ⟨_, ⟨a,rfl⟩, _, ⟨b,rfl⟩, h⟩
    exact ⟨a,b,h⟩
  · rintro ⟨a,b,h⟩
    exact ⟨_, ⟨a,rfl⟩, _, ⟨b,rfl⟩, h⟩

end FactorFamily
end LPP.Tube
