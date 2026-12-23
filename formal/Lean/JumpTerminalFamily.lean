import JumpStationaryTerminalDet
import JumpPreferredLower

noncomputable section
open MeasureTheory Set LPP.Stationary LPP.Directional LPP.Shape
namespace KpzJumpAudit.FiniteLPP

/-- All feasible starts at the earlier cut for a fixed terminal j.
Assume deterministic padding so the finite square contains the full
backward cone and all translated squares used to score it. -/
def terminalSeg (N t h j : ℕ) (ht : t+h≤N) (hj : h≤ j) (hpad : j+h≤N)
    (y : Fin (h+1)) : Segment N :=
  Seg.make N t (j-y.val) h y.val ht (by omega) (by omega)

theorem terminalSeg_end {N t h j : ℕ} (ht : t+h≤N) (hj : h≤ j) (hpad : j+h≤N)
    (y : Fin (h+1)) : Seg.endPos (terminalSeg N t h j ht hj hpad y)=j := by
  change j-y.val+y.val=j
  omega

def terminalScore {N t h j : ℕ} (ht : t+h≤N) (hj : h≤ j) (hpad : j+h≤N)
    (p q : ℝ) (μ : Measure ℝᵒᵈ) (useInput : Bool) (s : State) (y : Fin (h+1)) : ℝ :=
  let a := terminalSeg N t h j ht hj hpad y
  Seg.score a (fromStationary N s) q (p-q) +
    if useInput then stationaryInput p q a (j-preferredPos h μ q (p-q)) s else 0

def terminalMaxScore {N t h j : ℕ} (ht : t+h≤N) (hj : h≤ j) (hpad : j+h≤N)
    (p q : ℝ) (μ : Measure ℝᵒᵈ) (useInput : Bool) (s : State) : ℝ :=
  (Finset.univ : Finset (Fin (h+1))).sup' Finset.univ_nonempty
    (terminalScore ht hj hpad p q μ useInput s)

theorem terminalScore_le_max {N t h j : ℕ} (ht : t+h≤N) (hj : h≤ j) (hpad : j+h≤N)
    (p q : ℝ) (μ : Measure ℝᵒᵈ) (useInput : Bool) (s : State) (y : Fin (h+1)) :
    terminalScore ht hj hpad p q μ useInput s y≤terminalMaxScore ht hj hpad p q μ useInput s := by
  exact Finset.le_sup' _ (Finset.mem_univ y)

theorem terminal_preferred_no_input {N t h j : ℕ} (ht : t+h≤N) (hj : h≤ j) (hpad : j+h≤N)
    (p q : ℝ) (μ : Measure ℝᵒᵈ) (useInput : Bool) (s : State) :
    let y := preferredY h μ q (p-q)
    terminalScore ht hj hpad p q μ useInput s y=
      Seg.score (terminalSeg N t h j ht hj hpad y) (fromStationary N s) q (p-q) := by
  dsimp only
  unfold terminalScore stationaryInput
  change _ + (if useInput = true then centered p q (reflectedAt t (j-preferredPos h μ q (p-q)))
    (reflectedAt t (j-preferredPos h μ q (p-q))) s else 0)=_
  cases useInput <;> simp

/-- Pull the true shorter preferred-endpoint lower tail to the actual
stationary state (the same weights used by the optimizer). -/
theorem stationary_preferred_lower (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : LPP.ConditionB μ) (d : ℝ) :
    ∃ γ : ℝ,0<γ ∧ ∀ {ν : ProbabilityMeasure State},RecoveringLaw (iidLaw μ) ν →
      ∀ (N T t h j : ℕ) (ht : t+h≤N) (hj : h≤ j) (hpad : j+h≤N),h≤ T → ∀ z : ℝ,0≤z →
        let b := LPP.Landscape.intercept (simplex μ) d
        let A := timeScale T (μ : Measure ℝᵒᵈ) b d
        let a := terminalSeg N t h j ht hj hpad (preferredY h (μ : Measure ℝᵒᵈ) b d)
        (ν : Measure State).real {s | Seg.score a (fromStationary N s) b d≤ -z*A}≤
          Real.exp (1/2)*Real.exp (-γ*z) := by
  letI hd : IsProbabilityMeasure (μ : Measure ℝᵒᵈ) := inferInstanceAs (IsProbabilityMeasure μ)
  obtain ⟨γ,hγ,H⟩ := conditionB_preferred_lower_at_scale μ hμ d
  refine ⟨γ,hγ,?_⟩
  intro ν hν N T t h j ht hj hpad hh z hz
  let b := LPP.Landscape.intercept (simplex μ) d
  let A := timeScale T (μ : Measure ℝᵒᵈ) b d
  let y := preferredY h (μ : Measure ℝᵒᵈ) b d
  let a := terminalSeg N t h j ht hj hpad y
  let E : Set (Site h → ℝᵒᵈ) := {ω | endpointScore y ω b d≤ -z*A}
  have hmE : MeasurableSet E := measurableSet_le (endpoint_score_measurable y b d) measurable_const
  have hpres := (@Seg.env_law N a (μ : Measure ℝᵒᵈ) hd).comp (stationary_site_law N μ hν)
  have hset : {s | Seg.score a (fromStationary N s) b d≤ -z*A}=
    (Seg.env a ∘ fromStationary N) ⁻¹' E := rfl
  change (ν : Measure State).real {s | Seg.score a (fromStationary N s) b d≤ -z*A}≤_
  rw [hset,hpres.measureReal_preimage hmE.nullMeasurableSet]
  exact H T h hh z hz

#print axioms stationary_preferred_lower
#print axioms terminal_preferred_no_input
end KpzJumpAudit.FiniteLPP
