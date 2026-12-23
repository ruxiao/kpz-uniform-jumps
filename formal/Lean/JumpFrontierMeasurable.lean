import JumpActualFrontier

noncomputable section
open Classical MeasureTheory Set LPP
namespace KpzJumpAudit

theorem priced_lt_measurable {Ω : Type*} [MeasurableSpace Ω] (W : Ω→Site→ℝ)
    (hW : ∀ v,Measurable fun ω=>W ω v) (p q : ℝ) (a b v : Site) :
    MeasurableSet {ω | pricedPathScore (W ω) p a v < pricedPathScore (W ω) q b v} := by
  by_cases ha : a≤v <;> by_cases hb : b≤v
  · simp only [pricedPathScore,dite_eq_left ha,dite_eq_left hb,WithBot.coe_lt_coe]
    exact measurableSet_lt
      (measurable_const.add (measurable_passage_of_layers ha (fun i _ _=>hW i)))
      (measurable_const.add (measurable_passage_of_layers hb (fun i _ _=>hW i)))
  · simp [pricedPathScore,ha,hb]
  · simp [pricedPathScore,ha,hb]
  · simp [pricedPathScore,ha,hb]

theorem frontierCore_measurable {Ω : Type*} [MeasurableSpace Ω] (W : Ω→Site→ℝ)
    (hW : ∀ v,Measurable fun ω=>W ω v) (p : ℝ) (r u : ℤ) (n : ℕ) :
    Measurable (fun ω=>frontierCore (W ω) p r u n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    let t := firstCommon r u+(↑(n+1):ℤ)
    let b (ω : Ω) := frontierCore (W ω) p r u n
    let E := {ω | antidiagScore (W ω) 0 0 t (b ω) < antidiagScore (W ω) p (rightSource r u) t (b ω)}
    have he : E=⋃ x : ℤ,{ω | b ω=x}∩
        {ω | pricedPathScore (W ω) 0 0 (site x t)<pricedPathScore (W ω) p (rightSource r u) (site x t)} := by
      ext ω
      change (antidiagScore (W ω) 0 0 t (b ω) < antidiagScore (W ω) p (rightSource r u) t (b ω)) ↔ _
      simp only [mem_iUnion,mem_inter_iff,mem_setOf_eq]
      constructor
      · intro H
        exact ⟨b ω,rfl,H⟩
      · rintro ⟨x,hx,hp⟩
        dsimp only [antidiagScore]
        rwa [hx]
    have hm : MeasurableSet E := by
      rw [he]
      exact MeasurableSet.iUnion fun x=>(ih (measurableSet_singleton x)).inter
        (priced_lt_measurable W hW 0 p 0 (rightSource r u) (site x t))
    have hf : (fun ω=>frontierCore (W ω) p r u (n+1)) =
        fun ω=>if ω∈E then b ω else b ω+1 := by
      funext ω
      exact frontierCore_rec (W ω) p r u n
    rw [hf]
    exact Measurable.ite hm ih (ih.add measurable_const)

theorem actualFrontier_measurable {Ω : Type*} [MeasurableSpace Ω] (W : Ω→Site→ℝ)
    (hW : ∀ v,Measurable fun ω=>W ω v) (p : ℝ) (r u t : ℤ) :
    Measurable (fun ω=>actualFrontier (W ω) p r u t) :=
  frontierCore_measurable W hW p r u _

#print axioms actualFrontier_measurable
end KpzJumpAudit
