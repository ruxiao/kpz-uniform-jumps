import JumpFreshSlot

noncomputable section
open MeasureTheory Set
namespace KpzJumpAudit

variable {A : Type*} [MeasurableSpace A] {N : ℕ}

/-- An original-site reveal algorithm. On a hypothetical output array
it selects the next original index from the previously disclosed values.
It must choose different indices for different stages on every history.
No condition on future unread values is allowed. -/
structure OriginalSelector (N : ℕ) (A : Type*) [MeasurableSpace A] where
  desired : Fin N → (Fin N → A) → Fin N
  measurable : ∀ k, Measurable (desired k)
  depends_prefix : ∀ k ω ω', (∀ i : Fin N, i < k → ω i=ω' i) → desired k ω=desired k ω'
  distinct : ∀ ω, Function.Injective (fun k=>desired k ω)

def labelPerm (D : OriginalSelector N A) (ω : Fin N→A) : ℕ→Equiv.Perm (Fin N)
  | 0 => Equiv.refl _
  | m+1 => if h : m<N then
      (Equiv.swap ⟨m,h⟩ ((labelPerm D ω m).symm (D.desired ⟨m,h⟩ ω))).trans (labelPerm D ω m)
    else labelPerm D ω m

theorem labelPerm_prefix (D : OriginalSelector N A) (m : ℕ) (ω ω' : Fin N→A)
    (h : ∀ i : Fin N, i.val<m → ω i=ω' i) :
    labelPerm D ω m=labelPerm D ω' m := by
  induction m with
  | zero=>rfl
  | succ m ih =>
    rw [labelPerm,labelPerm]
    split
    · rename_i hm
      have H := ih (fun i hi=>h i (by omega))
      rw [H,D.depends_prefix ⟨m,hm⟩ ω ω' (fun i hi=>h i (by change i.val<m at hi;omega))]
    · exact ih (fun i hi=>h i (by omega))

/-- An already-filled slot always carries its requested original label. -/
theorem labelPerm_settled (D : OriginalSelector N A) (ω : Fin N→A) (m : ℕ)
    (i : Fin N) (hi : i.val<m) : labelPerm D ω m i=D.desired i ω := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [labelPerm]
    split
    · rename_i hm
      let k : Fin N := ⟨m,hm⟩
      let p := labelPerm D ω m
      let j := p.symm (D.desired k ω)
      change p (Equiv.swap k j i)=D.desired i ω
      by_cases he : i=k
      · subst i
        rw [Equiv.swap_apply_left]
        exact p.apply_symm_apply _
      · have hi' : i.val<m := by
          by_contra! H
          apply he
          apply Fin.ext
          change i.val=m
          omega
        have hij : i≠j := by
          intro hh
          have hlabel : p i=D.desired k ω := by rw [hh];exact p.apply_symm_apply _
          exact he (D.distinct ω ((ih hi').symm.trans hlabel))
        rw [Equiv.swap_apply_of_ne_of_ne he hij]
        exact ih hi'
    · rename_i hm
      exact ih (by have := i.isLt;omega)

def originalSlot (D : OriginalSelector N A) (k : Fin N) (ω : Fin N→A) : Fin N :=
    (labelPerm D ω k.val).symm (D.desired k ω)

theorem originalSlot_later (D : OriginalSelector N A) (k : Fin N) (ω : Fin N→A) :
    k≤originalSlot D k ω := by
  by_contra! h
  have h' := labelPerm_settled D ω k.val (originalSlot D k ω) h
  have H : labelPerm D ω k.val (originalSlot D k ω)=D.desired k ω := by
    unfold originalSlot;exact Equiv.apply_symm_apply _ _
  have he := D.distinct ω (h'.symm.trans H)
  exact (ne_of_lt h) he

theorem originalSlot_depends_prefix (D : OriginalSelector N A) (k : Fin N)
    (ω ω' : Fin N→A) (h : ∀ i : Fin N,i<k→ω i=ω' i) :
    originalSlot D k ω=originalSlot D k ω' := by
  unfold originalSlot
  rw [labelPerm_prefix D _ ω ω' h,D.depends_prefix k ω ω' h]

local instance : MeasurableSpace (Equiv.Perm (Fin N)) := ⊤
local instance : MeasurableSingletonClass (Equiv.Perm (Fin N)) := ⟨fun _ => trivial⟩

theorem labelPerm_measurable (D : OriginalSelector N A) (m : ℕ) :
    Measurable (fun ω=>labelPerm D ω m) := by
  induction m with
  |zero=>exact measurable_const
  |succ m ih =>
    simp only [labelPerm]
    split
    · rename_i hm
      let k : Fin N := ⟨m,hm⟩
      let f : Equiv.Perm (Fin N)×Fin N→Equiv.Perm (Fin N) :=
        fun z => (Equiv.swap k (z.1.symm z.2)).trans z.1
      have H : Measurable f := measurable_of_finite _
      exact H.comp (ih.prodMk (D.measurable k))
    · exact ih

theorem originalSlot_measurable (D : OriginalSelector N A) (k : Fin N) :
    Measurable (originalSlot D k) := by
  let f : Equiv.Perm (Fin N)×Fin N→Fin N := fun z=> z.1.symm z.2
  have H : Measurable f := measurable_of_finite _
  exact H.comp ((labelPerm_measurable D k.val).prodMk (D.measurable k))

def originalPrefixChoice (D : OriginalSelector N A) : PrefixChoice N A :=
  ⟨originalSlot D,originalSlot_measurable D,originalSlot_later D,originalSlot_depends_prefix D⟩

/-- Exact value-to-original-label simulation of the adaptive
transposition algorithm; labels are computed from only old outputs. -/
theorem original_simulation (D : OriginalSelector N A) (ω : Fin N→A) (m : ℕ) :
    let Z := adaptiveShuffle (originalPrefixChoice D) m ω
    ∀ i : Fin N,Z i=ω (labelPerm D Z m i) := by
  induction m with
  | zero => dsimp only;intro i;rfl
  | succ m ih =>
    dsimp only at ih ⊢
    rw [adaptiveShuffle]
    split
    · rename_i hm
      let k : Fin N := ⟨m,hm⟩
      let Z := adaptiveShuffle (originalPrefixChoice D) m ω
      let Z' := shuffleStep (originalPrefixChoice D) k Z
      have hpre (i : Fin N) (hi : i.val<m) : Z' i=Z i :=
        shuffleStep_old _ k i hi Z
      have hp : labelPerm D Z' m=labelPerm D Z m := labelPerm_prefix D m Z' Z hpre
      have hd : D.desired k Z'=D.desired k Z := D.depends_prefix k Z' Z hpre
      intro i
      change Z' i=ω (labelPerm D Z' (m+1) i)
      rw [labelPerm,dite_eq_left hm,hp,hd]
      change Z (Equiv.swap k (originalSlot D k Z) i)=
        ω ((labelPerm D Z m) (Equiv.swap k (originalSlot D k Z) i))
      exact ih _
    · rename_i hm
      intro i
      rw [labelPerm,dite_eq_right hm]
      exact ih i

/-- For the actual completion of the adaptive read sequence, every
filled slot equals the weight of its requested original index.
The whole output law is iid even though these indices depend on
previously read values. -/
theorem original_reveal_spec (D : OriginalSelector N A) (ω : Fin N→A) :
    let Z := adaptiveShuffle (originalPrefixChoice D) N ω
    ∀ i : Fin N, Z i=ω (D.desired i Z) := by
  intro Z i
  have H : Z i=ω (labelPerm D Z N i) := original_simulation D ω N i
  rw [labelPerm_settled D Z N i i.isLt] at H
  exact H

theorem original_reveal_preserving (μ : Measure A) [IsProbabilityMeasure μ]
    (D : OriginalSelector N A) :
    MeasurePreserving (adaptiveShuffle (originalPrefixChoice D) N)
      (Measure.pi fun _ : Fin N=>μ) (Measure.pi fun _ : Fin N=>μ) :=
  adaptiveShuffle_preserving μ _ N

#print axioms original_reveal_spec
#print axioms original_reveal_preserving
end KpzJumpAudit
