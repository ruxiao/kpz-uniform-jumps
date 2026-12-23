import JumpActualParallelL1
import JumpP2Full

noncomputable section
open MeasureTheory Set LPP.Stationary LPP.Directional LPP.Shape
namespace KpzJumpAudit.FiniteLPP

/-- Common terminal-window loss gives a fixed lower bound on the
absolute free maximum at its anchor station in the actual recovering
law. The same iid weight marginal is used, not a fresh copy. -/
theorem record_window_free_L1 {ν : ProbabilityMeasure State} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hν : RecoveringLaw (iidLaw μ) ν)
    {N t h j : ℕ} (ht : t+h≤N) (hj : h≤ j) (hp : j+h≤N)
    (p q A α : ℝ) (W : ℕ) (hW : 0<W) (hA : 0≤A) (hα : 0≤α)
    (hP2 : α≤(Measure.infinitePi (fun _ : Site N => (μ : Measure ℝᵒᵈ))).real
      (segEvent N (middleWindowPred t h j W true) q (p-q) (-A/8))ᶜ)
    (hi : Integrable (terminalMaxScore ht hj hp p q (μ : Measure ℝᵒᵈ) false) (ν : Measure State)) :
    α*(A/8)≤∫ s,|terminalMaxScore ht hj hp p q (μ : Measure ℝᵒᵈ) false s| ∂(ν : Measure State) := by
  let E := (segEvent N (middleWindowPred t h j W true) q (p-q) (-A/8))ᶜ
  let G := (fromStationary N) ⁻¹' E
  have hE : MeasurableSet E := (segEvent_measurable N (middleWindowPred t h j W true) q (p-q) (-A/8)).compl
  have hG : MeasurableSet G := hE.preimage (stationary_weights_measurable N)
  have hprob : α≤(ν : Measure State).real G := by
    rw [show G=(fromStationary N) ⁻¹' E from rfl,(stationary_site_law N μ hν).measureReal_preimage hE.nullMeasurableSet]
    exact hP2
  let V := terminalMaxScore ht hj hp p q (μ : Measure ℝᵒᵈ) false
  have hpoint (s : State) (hs : s∈G) : A/8≤|V s| := by
    obtain ⟨y,_,hy⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty : (Finset.univ : Finset (Fin (h+1))).Nonempty)
      (terminalScore ht hj hp p q (μ : Measure ℝᵒᵈ) false s)
    let a := terminalSeg N t h j ht hj hp y
    have ha : middleWindowPred t h j W true a := by
      refine ⟨rfl,rfl,?_⟩
      rw [terminalSeg_end]
      exact ⟨le_rfl,by omega⟩
    have hS : Seg.score a (fromStationary N s) q (p-q)< -A/8 := by
      by_contra! H
      exact hs ⟨a,ha,H⟩
    change V s=_ at hy
    rw [hy]
    change A/8≤|Seg.score a (fromStationary N s) q (p-q)+0|
    rw [add_zero,abs_of_nonpos (by linarith)]
    linarith only [hS]
  have hbound (s : State) : G.indicator (fun _ => A/8) s≤|V s| := by
    by_cases hs : s∈G
    · rw [indicator_of_mem hs];exact hpoint s hs
    · rw [indicator_of_notMem hs];exact abs_nonneg _
  have hI := integral_mono ((integrable_const (A/8)).indicator hG) hi.abs hbound
  rw [integral_indicator hG,setIntegral_const,smul_eq_mul] at hI
  exact (mul_le_mul_of_nonneg_right hprob (by positivity : 0≤A/8)).trans hI

#print axioms record_window_free_L1
end KpzJumpAudit.FiniteLPP
