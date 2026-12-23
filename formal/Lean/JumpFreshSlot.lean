import JumpAdaptiveShuffle
import Mathlib.Probability.Independence.Basic
noncomputable section
open MeasureTheory Set ProbabilityTheory
namespace KpzJumpAudit

variable {A : Type*} [MeasurableSpace A] {N : ℕ}

/-- All slots of the adaptively shuffled array remain jointly iid,
for every finite number of legal predictable swaps. -/
theorem adaptiveShuffle_iid (μ : Measure A) [IsProbabilityMeasure μ]
    (D : PrefixChoice N A) (m : ℕ) :
    iIndepFun (fun i : Fin N => fun ω => adaptiveShuffle D m ω i)
      (Measure.pi fun _ : Fin N=>μ) ∧
    ∀ i : Fin N, MeasurePreserving (fun ω=>adaptiveShuffle D m ω i)
      (Measure.pi fun _ : Fin N=>μ) μ := by
  let P := Measure.pi fun _ : Fin N=>μ
  have hF := adaptiveShuffle_preserving μ D m
  have h (i : Fin N) : MeasurePreserving (fun ω => adaptiveShuffle D m ω i) P μ :=
    (measurePreserving_eval (fun _ : Fin N=>μ) i).comp hF
  refine ⟨?_,h⟩
  apply (iIndepFun_iff_map_fun_eq_pi_map (fun i => (h i).measurable.aemeasurable)).mpr
  change P.map (adaptiveShuffle D m)=Measure.pi (fun i : Fin N=>P.map (fun ω=>adaptiveShuffle D m ω i))
  rw [hF.map_eq]
  simp_rw [(fun i : Fin N => (h i).map_eq)]

/-- Explicit conditional-freshness statement: the next selected
weight, moved to slot k, is independent of the *whole* prior prefix.
The prefix is unchanged by the kth swap. This covers an arbitrary
predictable unused-index choice (including a selected gap) once
expressed as PrefixChoice. -/
theorem next_selected_independent (μ : Measure A) [IsProbabilityMeasure μ]
    (D : PrefixChoice N A) (k : Fin N) :
    IndepFun (fun ω (i : {i : Fin N // i<k}) => adaptiveShuffle D k.val ω i.val)
      (fun ω => adaptiveShuffle D k.val ω (D.choose k (adaptiveShuffle D k.val ω)))
      (Measure.pi fun _ : Fin N=>μ) ∧
    MeasurePreserving (fun ω => adaptiveShuffle D k.val ω (D.choose k (adaptiveShuffle D k.val ω)))
      (Measure.pi fun _ : Fin N=>μ) μ := by
  let P := Measure.pi fun _ : Fin N=>μ
  let F := adaptiveShuffle D (k.val+1)
  obtain ⟨hi,hm⟩ := adaptiveShuffle_iid μ D (k.val+1)
  let S := {i : Fin N | i<k}
  let T := ({k}:Set (Fin N))
  have hdis : Disjoint S T := by
    rw [Set.disjoint_left]
    intro i hi hj
    change i<k at hi
    simp only [T,mem_singleton_iff] at hj
    subst i
    exact (lt_irrefl k) hi
  have H := hi.indepFun_set S T hdis (fun i => (hm i).measurable)
  have H' := H.comp measurable_id (measurable_pi_apply (⟨k,by simp [T]⟩ : T))
  change IndepFun (fun ω (i : {i : Fin N // i<k}) => F ω i.val) (fun ω=>F ω k) P at H'
  have hprefix : (fun ω (i : {i : Fin N // i<k})=>F ω i.val)=
      (fun ω (i : {i : Fin N // i<k})=>adaptiveShuffle D k.val ω i.val) := by
    funext ω i
    exact adaptiveShuffle_prefix_frozen D k.val (k.val+1) (by omega) i.val i.property ω
  have hread : (fun ω=>F ω k)=(fun ω=>adaptiveShuffle D k.val ω (D.choose k (adaptiveShuffle D k.val ω))) := by
    funext ω
    unfold F
    rw [adaptiveShuffle, dif_pos k.isLt]
    exact shuffleStep_read D k _
  rw [hprefix,hread] at H'
  have HK := hm k
  change MeasurePreserving (fun ω=>F ω k) P μ at HK
  rw [hread] at HK
  exact ⟨H',HK⟩

#print axioms adaptiveShuffle_iid
#print axioms next_selected_independent
end KpzJumpAudit
