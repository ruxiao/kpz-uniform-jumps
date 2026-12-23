import LPP.Model.Uniform
import LPP.Stationary.Limit
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic

noncomputable section
open Classical MeasureTheory ProbabilityTheory Set LPP LPP.Stationary
open scoped ENNReal
namespace KpzJumpAudit.FiniteLPP

variable {ι : Type*}

/-- The coordinate indexed by none carries the original iid field.
Each index i has a separate fresh copy indexed by some i. -/
def tubeCopyLaw (ι : Type*) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Measure (Option ι → Environment) :=
  Measure.infinitePi fun _ : Option ι => iid μ

instance tubeCopyLaw_probability (ι : Type*) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (tubeCopyLaw ι μ) := by
  unfold tubeCopyLaw
  infer_instance

def tubeSplice (C : ι → Set LPP.Site) (i : ι) (ω : Option ι → Environment) : Environment :=
  fun x => if x ∈ C i then ω none x else ω (some i) x

theorem tubeSplice_eqOn (C : ι → Set LPP.Site) (i : ι) (ω : Option ι → Environment) :
    Set.EqOn (ω none) (tubeSplice C i ω) (C i) :=
  fun x hx => by simp [tubeSplice, hx]

private def tubePick (C : ι → Set LPP.Site) (t : ι × LPP.Site) : Option ι × LPP.Site :=
  (if t.2 ∈ C t.1 then none else some t.1, t.2)

private theorem tubePick_injective (C : ι → Set LPP.Site)
    (hd : Pairwise fun i j => Disjoint (C i) (C j)) : Function.Injective (tubePick C) := by
  rintro ⟨i, x⟩ ⟨j, y⟩ he
  have hxy : x = y := congrArg Prod.snd he
  subst y
  have hij := congrArg Prod.fst he
  by_cases h : i = j
  · exact Prod.ext h rfl
  by_cases hi : x ∈ C i <;> by_cases hj : x ∈ C j
  · exact (Set.disjoint_left.mp (hd h) hi hj).elim
  all_goals simp [tubePick, hi, hj, h] at hij

variable (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (C : ι → Set LPP.Site) (hd : Pairwise fun i j => Disjoint (C i) (C j))
include hd

/-- Joint law of all recombined fields. Flatten the product, restrict
along the injective coordinate selection and regroup by tube. -/
theorem tubeSplice_joint :
    MeasurePreserving (fun ω i => tubeSplice C i ω)
      (tubeCopyLaw ι μ) (Measure.infinitePi fun _ : ι => iid μ) := by
  let M := Measure.infinitePi fun _ : Option ι × LPP.Site => μ
  let Q := Measure.infinitePi fun _ : ι × LPP.Site => μ
  let A := (MeasurableEquiv.curry (Option ι) LPP.Site ℝ).symm
  let B := MeasurableEquiv.curry ι LPP.Site ℝ
  let S := fun w : Option ι × LPP.Site → ℝ => fun t => w (tubePick C t)
  have hA : MeasurePreserving A (tubeCopyLaw ι μ) M :=
    ⟨A.measurable, Measure.infinitePi_map_curry_symm (fun (_ : Option ι) (_ : LPP.Site) => μ)⟩
  have hS : MeasurePreserving S M Q :=
    ⟨Measurable.of_eval fun _ => measurable_pi_apply _,
      Measure.map_infinitePi_infinitePi_of_inj
        (Ω := fun _ : Option ι × LPP.Site => ℝ) (P := fun _ => μ) (tubePick_injective C hd)⟩
  have hB : MeasurePreserving B Q (Measure.infinitePi fun _ : ι => iid μ) :=
    ⟨B.measurable, Measure.infinitePi_map_curry (fun (_ : ι) (_ : LPP.Site) => μ)⟩
  have he : (fun ω i => tubeSplice C i ω) = B ∘ S ∘ A := by
    funext ω i x
    change (if x ∈ C i then ω none x else ω (some i) x) =
      ω (if x ∈ C i then none else some i) x
    split <;> rfl
  rw [he]
  exact hB.comp (hS.comp hA)

theorem tubeSplice_marginal (i : ι) :
    MeasurePreserving (tubeSplice C i) (tubeCopyLaw ι μ) (iid μ) :=
  (measurePreserving_eval_infinitePi (fun _ : ι => iid μ) i).comp (tubeSplice_joint μ C hd)

theorem tubeSplice_independent : iIndepFun (tubeSplice C) (tubeCopyLaw ι μ) := by
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun i => (tubeSplice_marginal μ C hd i).measurable)]
  exact (tubeSplice_joint μ C hd).map_eq.trans (congrArg Measure.infinitePi
    (funext fun i => (tubeSplice_marginal μ C hd i).map_eq.symm))

variable [Fintype ι]

omit hd in
/-- The original field is a product projection. Its preimage identity
holds even for arbitrary sets, by the full rectangular product formula. -/
theorem tubeCopyLaw_original (E : Set Environment) :
    (tubeCopyLaw ι μ).real ((fun ω => ω none) ⁻¹' E) = (iid μ).real E := by
  unfold Measure.real tubeCopyLaw
  change ((Measure.infinitePi (fun _ : Option ι => iid μ)) (Function.eval none ⁻¹' E)).toReal = _
  rw [← Set.univ_pi_update_univ, Measure.infinitePi_eq_pi, Measure.pi_pi,
    Finset.prod_eq_single none]
  · simp
  · intro i _ hi
    simp [Function.update_of_ne hi]
  · simp

/-- The upper bound on an intersection only needs outer measures. In
particular no measurability assumptions on the bad sets are required. -/
theorem tube_event_bound (E G A B : ι → Set Environment)
    (hgood : ∀ i, ∀ ω ω' : Environment, Set.EqOn ω ω' (C i) →
      ω ∉ A i → ω' ∉ B i → ω ∈ E i → ω' ∈ G i) :
    (iid μ).real (⋂ i, E i) ≤
      ∏ i, (iid μ).real (G i) + ∑ i, ((iid μ).real (A i) + (iid μ).real (B i)) := by
  let P := tubeCopyLaw ι μ
  let O := fun ω : Option ι → Environment => ω none
  let Y := fun ω i => tubeSplice C i ω
  let D := fun i => O ⁻¹' A i ∪ tubeSplice C i ⁻¹' B i
  let H := Set.univ.pi G
  have hsub : O ⁻¹' (⋂ i, E i) ⊆ (Y ⁻¹' H) ∪ ⋃ i, D i := by
    intro ω hω
    by_cases h : ω ∈ ⋃ i, D i
    · exact Or.inr h
    left
    intro i _
    have hn : ω ∉ D i := fun hi => h (Set.mem_iUnion.mpr ⟨i, hi⟩)
    exact hgood i (O ω) (tubeSplice C i ω) (tubeSplice_eqOn C i ω)
      (fun ha => hn (Or.inl ha)) (fun hb => hn (Or.inr hb)) (Set.mem_iInter.mp hω i)
  have hG : P.real (Y ⁻¹' H) ≤ ∏ i, (iid μ).real (G i) := by
    have hs := (tubeSplice_joint μ C hd).measure_preimage_le H
    have ht := ENNReal.toReal_mono (measure_ne_top _ _) hs
    rw [Measure.infinitePi_eq_pi, Measure.pi_pi, ENNReal.toReal_prod] at ht
    exact ht
  have hD (i : ι) : P.real (D i) ≤ (iid μ).real (A i) + (iid μ).real (B i) := by
    refine (measureReal_union_le _ _).trans (add_le_add (tubeCopyLaw_original μ (ι := ι) _).le ?_)
    exact ENNReal.toReal_mono (measure_ne_top _ _)
      ((tubeSplice_marginal μ C hd i).measure_preimage_le _)
  rw [← tubeCopyLaw_original μ (ι := ι)]
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
    (add_le_add hG ((measureReal_iUnion_fintype_le D).trans (Finset.sum_le_sum fun i _ => hD i))))

theorem uniform_tube_event_bound (E G A B : ι → Set Environment)
    (hgood : ∀ i, ∀ ω ω' : Environment, Set.EqOn ω ω' (C i) →
      ω ∉ A i → ω' ∉ B i → ω ∈ E i → ω' ∈ G i) :
    (iid uniformWeights).real (⋂ i, E i) ≤
      ∏ i, (iid uniformWeights).real (G i) +
      ∑ i, ((iid uniformWeights).real (A i) + (iid uniformWeights).real (B i)) :=
  tube_event_bound uniformWeights C hd E G A B hgood

#print axioms tubeSplice_marginal
#print axioms tubeSplice_independent
#print axioms uniform_tube_event_bound
end KpzJumpAudit.FiniteLPP
