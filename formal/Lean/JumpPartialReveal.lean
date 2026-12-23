import JumpOriginalIndexReveal

noncomputable section
open MeasureTheory Set
namespace KpzJumpAudit
variable {A : Type*} [MeasurableSpace A] {N M : ℕ}

/-- A finite list of m≤N original sites to expose, in adaptive order.
The original array may contain more sites than are needed. -/
structure PartialSelector (N M : ℕ) (A : Type*) [MeasurableSpace A] where
  bound : M≤N
  desired : Fin M → (Fin N→A) → Fin N
  measurable : ∀ k, Measurable (desired k)
  depends_prefix : ∀ k ω ω', (∀ i : Fin N,i.val<k.val→ω i=ω' i) → desired k ω=desired k ω'
  distinct : ∀ ω, Function.Injective (fun k=>desired k ω)

def partialPerm (D : PartialSelector N M A) (ω : Fin N→A) : ℕ→Equiv.Perm (Fin N)
  | 0 => Equiv.refl _
  | n+1 => if h : n<M then
      (Equiv.swap ⟨n,lt_of_lt_of_le h D.bound⟩
        ((partialPerm D ω n).symm (D.desired ⟨n,h⟩ ω))).trans (partialPerm D ω n)
    else partialPerm D ω n

theorem partialPerm_prefix (D : PartialSelector N M A) (n : ℕ) (ω ω' : Fin N→A)
    (h : ∀ i : Fin N,i.val<n→ω i=ω' i) :
    partialPerm D ω n=partialPerm D ω' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [partialPerm,partialPerm];split
    · rename_i hn
      have H := ih (fun i hi=>h i (by omega))
      rw [H,D.depends_prefix ⟨n,hn⟩ ω ω' (fun i hi=>h i (by change i.val<n at hi;omega))]
    · exact ih (fun i hi=>h i (by omega))

theorem partialPerm_settled (D : PartialSelector N M A) (ω : Fin N→A)
    (n : ℕ) (i : Fin M) (hi : i.val<n) :
    partialPerm D ω n ⟨i.val,lt_of_lt_of_le i.isLt D.bound⟩=D.desired i ω := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [partialPerm]
    split
    · rename_i hn
      let k : Fin M := ⟨n,hn⟩
      let K : Fin N := ⟨n,lt_of_lt_of_le hn D.bound⟩
      let I : Fin N := ⟨i.val,lt_of_lt_of_le i.isLt D.bound⟩
      let p := partialPerm D ω n
      let j := p.symm (D.desired k ω)
      change p (Equiv.swap K j I)=D.desired i ω
      by_cases he : i=k
      · subst i
        change p (Equiv.swap K j K)=_
        rw [Equiv.swap_apply_left]
        exact p.apply_symm_apply _
      · have hi' : i.val<n := by
          by_contra! H
          apply he
          apply Fin.ext
          change i.val=n
          omega
        have hIK : I≠K := by
          intro H
          have H' : I.val=K.val := congrArg (fun z : Fin N => z.val) H
          exact he (Fin.ext H')
        have hIJ : I≠j := by
          intro hh
          have hlabel : p I=D.desired k ω := by rw [hh];exact p.apply_symm_apply _
          exact he (D.distinct ω ((ih hi').symm.trans hlabel))
        rw [Equiv.swap_apply_of_ne_of_ne hIK hIJ]
        exact ih hi'
    · rename_i hn
      exact ih (by have := i.isLt;omega)

local instance : MeasurableSpace (Equiv.Perm (Fin N)) := ⊤
local instance : MeasurableSingletonClass (Equiv.Perm (Fin N)) := ⟨fun _ => trivial⟩

theorem partialPerm_measurable (D : PartialSelector N M A) (n : ℕ) :
    Measurable (fun ω=>partialPerm D ω n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    simp only [partialPerm];split
    · rename_i hn
      let k : Fin M := ⟨n,hn⟩
      let K : Fin N := ⟨n,lt_of_lt_of_le hn D.bound⟩
      let f : Equiv.Perm (Fin N)×Fin N→Equiv.Perm (Fin N) :=
        fun z => (Equiv.swap K (z.1.symm z.2)).trans z.1
      have H : Measurable f := measurable_of_finite _
      exact H.comp (ih.prodMk (D.measurable k))
    · exact ih

/-- Fill the unused labels by a deterministic permutation computed
from the disclosed prefix, not from any unrevealed values. -/
def extendPartial (D : PartialSelector N M A) : OriginalSelector N A where
  desired k ω := if h : k.val<M then D.desired ⟨k.val,h⟩ ω else partialPerm D ω M k
  measurable k := by
    split
    · exact D.measurable _
    · have H : Measurable (fun p : Equiv.Perm (Fin N)=>p k) := measurable_of_finite _
      exact H.comp (partialPerm_measurable D M)
  depends_prefix k ω ω' h := by
    split
    · exact D.depends_prefix _ ω ω' h
    · rename_i hk
      rw [partialPerm_prefix D M ω ω' (fun i hi=>h i (by change i.val<k.val;omega))]
  distinct ω := by
    intro i j he
    have hEq (k : Fin N) :
        (if h : k.val<M then D.desired ⟨k.val,h⟩ ω else partialPerm D ω M k) =
          partialPerm D ω M k := by
      split
      · rename_i hk
        exact (partialPerm_settled D ω M ⟨k.val,hk⟩ hk).symm
      · rfl
    exact (partialPerm D ω M).injective ((hEq i).symm.trans (he.trans (hEq j)))

/-- A partial adaptive reveal is completed without reading future
weights. It has the same iid full-array law via the shuffle and
agrees with every requested original index in its first M slots. -/
theorem partial_reveal_spec (D : PartialSelector N M A) (ω : Fin N→A) :
    let Z := adaptiveShuffle (originalPrefixChoice (extendPartial D)) N ω
    ∀ i : Fin M, Z ⟨i.val,lt_of_lt_of_le i.isLt D.bound⟩=ω (D.desired i Z) := by
  intro Z i
  have H := original_reveal_spec (extendPartial D) ω (⟨i.val,lt_of_lt_of_le i.isLt D.bound⟩ : Fin N)
  change Z ⟨i.val,lt_of_lt_of_le i.isLt D.bound⟩=ω (if h : i.val<M then D.desired ⟨i.val,h⟩ Z else partialPerm D Z M _) at H
  rw [dite_eq_left i.isLt] at H
  exact H

theorem partial_reveal_preserving (μ : Measure A) [IsProbabilityMeasure μ]
    (D : PartialSelector N M A) :
    MeasurePreserving (adaptiveShuffle (originalPrefixChoice (extendPartial D)) N)
      (Measure.pi fun _ : Fin N=>μ) (Measure.pi fun _ : Fin N=>μ) :=
  original_reveal_preserving μ _

#print axioms partial_reveal_spec
#print axioms partial_reveal_preserving
end KpzJumpAudit
