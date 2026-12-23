import JumpTerminalTube

noncomputable section
open MeasureTheory Set ProbabilityTheory LPP.Stationary LPP.Directional
namespace KpzJumpAudit.FiniteLPP

/-- The terminal tube depends only on the common pattern of path
scores in a translated local square. -/
theorem terminalTube_translate {N t h j : ℕ} (ht : t+h≤N) (hj : h≤ j) (hpad : j+h≤N)
    (ht2 : t+2*h≤N) (b d v R F : ℝ) (ω : Site N → ℝᵒᵈ) :
    terminalTubeValue ht hj hpad b d v R F ω=
      terminalTubeValue (N:=2*h) (t:=0) (j:=h) (by omega) le_rfl (by omega)
        b d v R F (fun x => ω (translateSite N t (j-h) (2*h) ht2 (by omega) x)) := by
  classical
  unfold terminalTubeValue
  congr 1
  funext X
  cases X with
  | none => rfl
  | some P =>
    change terminalTubePathScore ht hj hpad b d v R F ω P=
      terminalTubePathScore (N:=2*h) (t:=0) (j:=h) (by omega) le_rfl (by omega)
        b d v R F (fun x => ω (translateSite N t (j-h) (2*h) ht2 (by omega) x)) P
    unfold terminalTubePathScore
    split_ifs with hf
    · congr 1
      have he : Seg.env (terminalSeg N t h j ht hj hpad P.1) ω =
          Seg.env (terminalSeg (2*h) 0 h h (by omega) le_rfl (by omega) P.1)
            (fun x => ω (translateSite N t (j-h) (2*h) ht2 (by omega) x)) := by
        funext x
        unfold Seg.env
        congr 1
        apply Prod.ext <;> apply Fin.ext
        · change t+x.1.val=t+(0+x.1.val)
          omega
        · change j-P.1.val+x.2.val=(j-h)+(h-P.1.val+x.2.val)
          omega
      rw [he]
      rfl
    · rfl

/-- Independent identically distributed truncated scores in parallel
tubes in the same recovering law. No independence assumption about
the stationary input is required. -/
theorem stationary_parallel_tubes {ν : ProbabilityMeasure State}
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hν : RecoveringLaw (iidLaw μ) ν)
    (N t h j j' : ℕ) (ht : t+h≤N) (ht2 : t+2*h≤N)
    (hj : h≤ j) (hj' : h≤ j') (hp : j+h≤N) (hp' : j'+h≤N)
    (b d v R F : ℝ) (hsep : 2*R < |(j:ℝ)-j'|) :
    let X := fun s => terminalTubeValue ht hj hp b d v R F (fromStationary N s)
    let Y := fun s => terminalTubeValue ht hj' hp' b d v R F (fromStationary N s)
    IndepFun X Y (ν : Measure State) ∧ IdentDistrib X Y (ν : Measure State) (ν : Measure State) := by
  letI hd : IsProbabilityMeasure (μ : Measure ℝᵒᵈ) := inferInstanceAs (IsProbabilityMeasure μ)
  let P := Measure.infinitePi (fun _ : Site N => (μ : Measure ℝᵒᵈ))
  let U := terminalTubeValue ht hj hp b d v R F
  let V := terminalTubeValue ht hj' hp' b d v R F
  let X := fun s => U (fromStationary N s)
  let Y := fun s => V (fromStationary N s)
  have hU : Measurable U := terminalTubeValue_measurable .. 
  have hV : Measurable V := terminalTubeValue_measurable ..
  have hpres := stationary_site_law N μ hν
  have hind : IndepFun U V P :=
    @product_functions_independent (Site N) ℝᵒᵈ ℝ ℝ _ _ _
      (fun _ => (μ : Measure ℝᵒᵈ)) (fun _ => hd) (OrderDual.toDual (0:ℝ))
      (terminalTubeSet N t h j v R) (terminalTubeSet N t h j' v R)
      (terminalTubeSet_disjoint N t h j j' v R hsep) U V hU hV
      (fun _ _ H => terminalTubeValue_read ht hj hp b d v R F H)
      (fun _ _ H => terminalTubeValue_read ht hj' hp' b d v R F H)
  have hX : Measurable X := hU.comp hpres.measurable
  have hY : Measurable Y := hV.comp hpres.measurable
  have hbase := terminalTubeValue_measurable (N:=2*h) (t:=0) (h:=h) (j:=h) (by omega) (by omega) (by omega) b d v R F
  let Z := terminalTubeValue (N:=2*h) (t:=0) (j:=h) (by omega) le_rfl (by omega) b d v R F
  let a := fun (ω : Site N → ℝᵒᵈ) x => ω (translateSite N t (j-h) (2*h) ht2 (by omega) x)
  let a' := fun (ω : Site N → ℝᵒᵈ) x => ω (translateSite N t (j'-h) (2*h) ht2 (by omega) x)
  have ha := @translated_law (μ : Measure ℝᵒᵈ) hd N t (j-h) (2*h) ht2 (by omega)
  have ha' := @translated_law (μ : Measure ℝᵒᵈ) hd N t (j'-h) (2*h) ht2 (by omega)
  have hUa : U=Z∘a := funext fun ω => terminalTube_translate ht hj hp ht2 b d v R F ω
  have hVa : V=Z∘a' := funext fun ω => terminalTube_translate ht hj' hp' ht2 b d v R F ω
  refine ⟨?_,⟨hX.aemeasurable,hY.aemeasurable,?_⟩⟩
  · change IndepFun (U∘fromStationary N) (V∘fromStationary N) (ν : Measure State)
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro S T hS hT
    change (ν : Measure State) ((fromStationary N) ⁻¹' (U ⁻¹' S ∩ V ⁻¹' T))=
      (ν : Measure State) ((fromStationary N) ⁻¹' (U ⁻¹' S)) *
        (ν : Measure State) ((fromStationary N) ⁻¹' (V ⁻¹' T))
    rw [←Measure.map_apply hpres.measurable ((hS.preimage hU).inter (hT.preimage hV)),
      ←Measure.map_apply hpres.measurable (hS.preimage hU),
      ←Measure.map_apply hpres.measurable (hT.preimage hV),hpres.map_eq]
    exact hind.measure_inter_preimage_eq_mul S T hS hT
  · change Measure.map (U∘fromStationary N) (ν : Measure State)=
      Measure.map (V∘fromStationary N) (ν : Measure State)
    rw [←Measure.map_map hU hpres.measurable,←Measure.map_map hV hpres.measurable,hpres.map_eq,hUa,hVa,
      ←Measure.map_map hbase ha.measurable,←Measure.map_map hbase ha'.measurable,ha.map_eq,ha'.map_eq]

#print axioms terminalTube_translate
#print axioms stationary_parallel_tubes
end KpzJumpAudit.FiniteLPP
