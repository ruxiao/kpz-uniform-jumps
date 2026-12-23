module

public import LPP.Tube.FactorPair

/-!
# Products over lists of disjoint witnesses, p. 47

An admissible list chooses one factor per family and the chosen supports
are pairwise disjoint. Bundling a list preserves both the product of the
values and the union of the supports. Induction uses the two-factor bound.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace LPP.Tube

def Factor.unionSites : List Factor → Finset Site
  | [] => ∅
  | a :: l => a.sites ∪ Factor.unionSites l

theorem Factor.disjoint_unionSites (S : Finset Site) (l : List Factor) :
    Disjoint S (Factor.unionSites l) ↔ ∀ a ∈ l, Disjoint S a.sites := by
  induction l with
  | nil => simp [unionSites]
  | cons a l ih => simp [unionSites, ih]

namespace FactorFamily

def bundle : List FactorFamily → FactorFamily
  | [] => ⟨{Factor.unit}, countable_singleton _⟩
  | A :: l => A.pair (bundle l)

def Admissible (l : List FactorFamily) (ts : List Factor) : Prop :=
  List.Forall₂ (fun t A => t ∈ A.factors) ts l ∧
  ts.Pairwise (fun a b => Disjoint a.sites b.sites)

/-- The supremum in the multi-factor version of Lemma 3.4. -/
def listPeak (l : List FactorFamily) (ω : Site → ℝ) : ℝ≥0∞ :=
  ⨆ ts : {ts // Admissible l ts}, (ts.val.map fun a => a.value ω).prod

theorem mem_bundle_of_admissible {l : List FactorFamily} {ts : List Factor}
    (h : Admissible l ts) (ω : Site → ℝ) :
    ∃ a ∈ (bundle l).factors, a.sites = Factor.unionSites ts ∧
      a.value ω = (ts.map fun b => b.value ω).prod := by
  obtain ⟨ht,hp⟩ := h
  induction ht with
  | nil => exact ⟨Factor.unit, mem_singleton _, rfl, rfl⟩
  | @cons a A us l ha _ ih =>
    obtain ⟨hd,hp'⟩ := List.pairwise_cons.mp hp
    obtain ⟨b,hb,hs,hx⟩ := ih hp'
    have hab : Disjoint a.sites b.sites := by
      rw [hs]
      exact (Factor.disjoint_unionSites ..).mpr hd
    exact ⟨a.combine b, ⟨a,ha,b,hb,hab,rfl⟩, congrArg (a.sites ∪ ·) hs,
      congrArg (a.value ω * ·) hx⟩

theorem prod_le_peak_bundle {l : List FactorFamily} {ts : List Factor}
    (h : Admissible l ts) (ω : Site → ℝ) :
    (ts.map fun a => a.value ω).prod ≤ (bundle l).peak ω := by
  obtain ⟨a,ha,-,hx⟩ := mem_bundle_of_admissible h ω
  rw [← hx]
  exact value_le_peak ha ω

@[simp] theorem peak_bundle_nil (ω : Site → ℝ) : (bundle []).peak ω = 1 := by
  apply le_antisymm
  · refine peak_le fun a ha => ?_
    have he : a = Factor.unit := ha
    subst a
    exact le_rfl
  · exact value_le_peak (A := bundle []) (a := Factor.unit) (mem_singleton _) ω

theorem mean_bundle_le (μ : Measure ℝ) [IsProbabilityMeasure μ] (l : List FactorFamily) :
    (bundle l).mean μ ≤ (l.map fun A => A.mean μ).prod := by
  induction l with
  | nil => simp [mean]
  | cons A l ih =>
    rw [bundle, List.map_cons, List.prod_cons]
    exact (mean_pair_le μ A (bundle l)).trans (mul_le_mul' le_rfl ih)

theorem admissible_of_mem_bundle {l : List FactorFamily} {a : Factor}
    (h : a ∈ (bundle l).factors) (ω : Site → ℝ) :
    ∃ ts, Admissible l ts ∧ Factor.unionSites ts = a.sites ∧
      (ts.map fun b => b.value ω).prod = a.value ω := by
  induction l generalizing a with
  | nil =>
    have he : a = Factor.unit := h
    subst a
    exact ⟨[], ⟨.nil, .nil⟩, rfl, rfl⟩
  | cons A l ih =>
    obtain ⟨a,ha,b,hb,hd,rfl⟩ := h
    obtain ⟨ts, ⟨ht,hp⟩, hs, hx⟩ := ih hb
    refine ⟨a :: ts, ⟨.cons ha ht, List.pairwise_cons.mpr ⟨?_,hp⟩⟩, ?_, ?_⟩
    · exact (Factor.disjoint_unionSites a.sites ts).mp (hs.symm ▸ hd)
    · exact congrArg (a.sites ∪ ·) hs
    · exact congrArg (a.value ω * ·) hx

theorem listPeak_eq (l : List FactorFamily) (ω : Site → ℝ) :
    listPeak l ω = (bundle l).peak ω := by
  apply le_antisymm
  · exact iSup_le fun ts => prod_le_peak_bundle ts.property ω
  · refine peak_le fun a ha => ?_
    obtain ⟨ts,ht,-,hx⟩ := admissible_of_mem_bundle ha ω
    rw [← hx]
    exact le_iSup (fun us : {us // Admissible l us} =>
      (us.val.map fun b => b.value ω).prod) ⟨ts,ht⟩

theorem measurable_listPeak (l : List FactorFamily) : Measurable (listPeak l) := by
  rw [show listPeak l = (bundle l).peak by funext ω; exact listPeak_eq l ω]
  exact (bundle l).measurable_peak

/-- Disjoint occurrence for nonnegative products over an arbitrary finite
list of countable families, with the empty product interpreted as one. -/
theorem mean_list_le (μ : Measure ℝ) [IsProbabilityMeasure μ] (l : List FactorFamily) :
    (∫⁻ ω, listPeak l ω ∂iid μ) ≤ (l.map fun A => A.mean μ).prod := by
  simp_rw [listPeak_eq]
  exact mean_bundle_le μ l

end FactorFamily
end LPP.Tube
