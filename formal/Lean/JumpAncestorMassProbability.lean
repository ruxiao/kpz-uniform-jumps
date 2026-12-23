import JumpAncestorMassTransport
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

noncomputable section
open Classical MeasureTheory Set Finset
namespace KpzJumpAudit
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Spatial translation invariance of the actual two-coordinate
ancestor law implies equality of survival and adjacent-change
probabilities. This is a finite mass transport, not an ergodic limit. -/
theorem ancestor_survival_probability (μ : Measure Ω) [IsProbabilityMeasure μ]
    (a : Ω→ℤ→ℤ) (n : ℕ) (ha : ∀ s,Monotone (a s))
    (hb : ∀ s x,a s x≤x ∧ x≤a s x+n)
    (hm : ∀ x,Measurable (fun s=>a s x))
    (hshift : ∀ k : ℕ,k≤n →
      μ.real {s | a s k=0 ∧ 0<a s ((k:ℤ)+1)} =
      μ.real {s | a s 0=-(k:ℤ) ∧ -(k:ℤ)<a s 1}) :
    μ.real {s | ∃ x,a s x=0}=μ.real {s | a s 0≠a s 1} := by
  let r := Finset.range (n+1)
  let E (k : ℕ) := {s | a s k=0 ∧ 0<a s ((k:ℤ)+1)}
  let F (k : ℕ) := {s | a s 0=-(k:ℤ) ∧ -(k:ℤ)<a s 1}
  have hE : {s | ∃ x,a s x=0}=⋃ k∈r,E k := by
    ext s
    simp only [mem_setOf_eq,mem_iUnion]
    constructor
    · intro hs
      obtain ⟨x,hx,_⟩ := (ancestor_exit_unique (a s) (ha s) n (hb s) 0).mp hs
      obtain ⟨hmem,hx0,hx1⟩ := hx
      have hbounds := Finset.mem_Icc.mp hmem
      have hcast : (x.toNat:ℤ)=x := Int.toNat_of_nonneg hbounds.1
      refine ⟨x.toNat,Finset.mem_range.mpr ?_,?_⟩
      · have : (x.toNat:ℤ)≤n := by omega
        omega
      · simpa only [E,mem_setOf_eq,hcast] using And.intro hx0 hx1
    · rintro ⟨k,hk,h⟩
      exact ⟨(k:ℤ),h.1⟩
  have hF : {s | a s 0≠a s 1}=⋃ k∈r,F k := by
    ext s
    simp only [mem_setOf_eq,mem_iUnion]
    constructor
    · intro hs
      have h0 := hb s 0
      have hlt := lt_of_le_of_ne (ha s (by omega : (0:ℤ)≤1)) hs
      let k := (-a s 0).toNat
      have hcast : (k:ℤ)=-a s 0 := Int.toNat_of_nonneg (by omega)
      refine ⟨k,Finset.mem_range.mpr (by omega),?_⟩
      change a s 0=-(k:ℤ) ∧ -(k:ℤ)<a s 1
      omega
    · rintro ⟨k,hk,h⟩
      exact fun he=>by have h' := h.1;have h'' := h.2;omega
  have hEm (k : ℕ) : MeasurableSet (E k) :=
    (measurableSet_eq_fun (hm _) measurable_const).inter (measurableSet_lt measurable_const (hm _))
  have hFm (k : ℕ) : MeasurableSet (F k) :=
    (measurableSet_eq_fun (hm _) measurable_const).inter (measurableSet_lt measurable_const (hm _))
  have hEd : PairwiseDisjoint (↑r) E := by
    intro j hj k hk hne
    apply Set.disjoint_left.mpr
    intro s hjs hks
    rcases lt_or_gt_of_ne hne with h|h
    · have H := ha s (show (j:ℤ)+1≤k by omega)
      change a s j=0 ∧ 0<a s ((j:ℤ)+1) at hjs
      change a s k=0 ∧ 0<a s ((k:ℤ)+1) at hks
      omega
    · have H := ha s (show (k:ℤ)+1≤j by omega)
      change a s j=0 ∧ 0<a s ((j:ℤ)+1) at hjs
      change a s k=0 ∧ 0<a s ((k:ℤ)+1) at hks
      omega
  have hFd : PairwiseDisjoint (↑r) F := by
    intro j hj k hk hne
    apply Set.disjoint_left.mpr
    intro s hjs hks
    change a s 0=-(j:ℤ) ∧ _ at hjs
    change a s 0=-(k:ℤ) ∧ _ at hks
    omega
  rw [hE,hF,measureReal_biUnion_finset hEd (fun k _=>hEm k),
    measureReal_biUnion_finset hFd (fun k _=>hFm k)]
  exact Finset.sum_congr rfl fun k hk=>hshift k (by have := Finset.mem_range.mp hk;omega)

#print axioms ancestor_survival_probability
end KpzJumpAudit
