import JumpTerminalMoments

noncomputable section
open MeasureTheory Set LPP.Stationary LPP.Directional
namespace KpzJumpAudit.FiniteLPP

theorem stationary_weights_measurable (N : ℕ) : Measurable (fromStationary N) :=
  Measurable.of_eval fun _ => (measurable_pi_apply _).comp continuous_weights.measurable

theorem terminalScore_measurable {N t h j : ℕ} (ht : t+h≤N) (hj : h≤ j) (hp : j+h≤N)
    (p q : ℝ) (μ : Measure ℝᵒᵈ) (useInput : Bool) (y : Fin (h+1)) :
    Measurable (fun s => terminalScore ht hj hp p q μ useInput s y) := by
  unfold terminalScore
  apply Measurable.add ((Seg.score_measurable _ _ _).comp (stationary_weights_measurable N))
  cases useInput
  · exact measurable_const
  · exact measurable_centered ..

theorem terminalBad_measurable {N T t h j : ℕ} (ht : t+h≤N) (hj : h≤ j) (hp : j+h≤N)
    (μ : Measure ℝᵒᵈ) (p q K κ z : ℝ) :
    MeasurableSet (terminalBad (T:=T) ht hj hp μ p q K κ z) := by
  classical
  unfold terminalBad
  dsimp only
  rw [← compl_ofPred]
  apply MeasurableSet.compl
  simp only [ofPred_forall]
  apply MeasurableSet.iInter
  intro u
  simp only [ofPred_and]
  refine (measurableSet_le measurable_const ((terminalMaxScore_measurable ht hj hp p q μ u).div_const _)).inter
    ((measurableSet_le ((terminalMaxScore_measurable ht hj hp p q μ u).div_const _) measurable_const).inter ?_)
  simp only [ofPred_forall]
  apply MeasurableSet.iInter
  intro y
  apply MeasurableSet.iInter
  intro P
  let a := terminalSeg N t h j ht hj hp y
  let E : Set State := {s | terminalScore ht hj hp p q μ u s y=terminalMaxScore ht hj hp p q μ u s}
  let F : Set State := {s | prefixScore (Seg.env a (fromStationary N s)) q (p-q) P h=
    Seg.score a (fromStationary N s) q (p-q)}
  have hE : MeasurableSet E := measurableSet_eq_fun (terminalScore_measurable ht hj hp p q μ u y)
    (terminalMaxScore_measurable ht hj hp p q μ u)
  have hF : MeasurableSet F := measurableSet_eq_fun
    ((measurable_prefixScore P q (p-q) h).comp ((Measurable.of_eval fun _ => measurable_pi_apply _).comp (stationary_weights_measurable N)))
    ((Seg.score_measurable a q (p-q)).comp (stationary_weights_measurable N))
  let v := (preferredPos T μ q (p-q):ℝ)/T
  let W := timeWidth T μ q (p-q) K
  let G : Prop := ∀ i j' : ℕ,i≤ h → j'≤ h → |Seg.pathMoving a P v i-Seg.pathMoving a P v j'|≤(6*z/κ+1)*W
  change MeasurableSet {s | s∈E → s∈F → G}
  by_cases hG : G
  · rw [show {s | s∈E → s∈F → G} = univ by ext s; simp [hG]]
    exact MeasurableSet.univ
  · rw [show {s | s∈E → s∈F → G} = Eᶜ∪Fᶜ by ext s; simp [hG]; tauto]
    exact hE.compl.union hF.compl

#print axioms terminalBad_measurable
end KpzJumpAudit.FiniteLPP
