import JumpCenterWindowInputs
import JumpTerminalBadMeas
import JumpTerminalMeas

noncomputable section
open Classical MeasureTheory Set LPP.Stationary LPP.Directional LPP.Shape LPP.Landscape
namespace KpzJumpAudit.FiniteLPP

def centerWindowBad {N T i : ℕ} (hTN : T≤N) (hi : i+T≤N)
    (μ : Measure ℝᵒᵈ) (p b K κ z : ℝ) : Set State :=
  let d := p-b
  let A := timeScale T μ b d
  let W := timeWidth T μ b d K
  let c := preferredPos T μ b d
  {s | fromStationary N s∈normalizedTerminalStrip N T μ b d K κ i z} ∪
    directionalBarrierEvent p b (reflectedAt 0 i) (1,-1) W A (κ/4) z ∪
    ancestorPreferredBad N T i μ b d z hTN hi ∪
    {s | z*A < centeredMax p b (reflectedAt T (i+c)) (1,-1) W s}

theorem centerWindowBad_measurable {N T i : ℕ} (hTN : T≤N) (hi : i+T≤N)
    (μ : Measure ℝᵒᵈ) (p b K κ z : ℝ) : MeasurableSet (centerWindowBad hTN hi μ p b K κ z) := by
  unfold centerWindowBad
  dsimp only
  apply MeasurableSet.union
  · apply MeasurableSet.union
    · exact ((normalizedTerminalStrip_measurable N T μ b (p-b) K κ i z).preimage
        (stationary_weights_measurable N)).union (directionalBarrier_measurable ..)
    · exact measurableSet_le ((Seg.score_measurable _ _ _).comp (stationary_weights_measurable N)) measurable_const
  · exact measurableSet_lt measurable_const (measurable_centeredMax ..)

theorem centerWindowBad_bound {N T i : ℕ} (hTN : T≤N) (hi : i+T≤N)
    (μ : Measure ℝᵒᵈ) (p b K κ z : ℝ) (ν : ProbabilityMeasure State) :
    let A := timeScale T μ b (p-b)
    let W := timeWidth T μ b (p-b) K
    let c := preferredPos T μ b (p-b)
    (ν:Measure State).real (centerWindowBad hTN hi μ p b K κ z)≤
      (ν:Measure State).real {s | fromStationary N s∈normalizedTerminalStrip N T μ b (p-b) K κ i z}+
      (ν:Measure State).real (directionalBarrierEvent p b (reflectedAt 0 i) (1,-1) W A (κ/4) z)+
      (ν:Measure State).real (ancestorPreferredBad N T i μ b (p-b) z hTN hi)+
      (ν:Measure State).real {s | z*A < centeredMax p b (reflectedAt T (i+c)) (1,-1) W s} := by
  dsimp only
  let A := timeScale T μ b (p-b)
  let W := timeWidth T μ b (p-b) K
  let c := preferredPos T μ b (p-b)
  let E : Set State := {s | fromStationary N s∈normalizedTerminalStrip N T μ b (p-b) K κ i z}
  let F := directionalBarrierEvent p b (reflectedAt 0 i) (1,-1) W A (κ/4) z
  let H := ancestorPreferredBad N T i μ b (p-b) z hTN hi
  let O : Set State := {s | z*A < centeredMax p b (reflectedAt T (i+c)) (1,-1) W s}
  change (ν:Measure State).real (E∪F∪H∪O)≤(ν:Measure State).real E+(ν:Measure State).real F+(ν:Measure State).real H+(ν:Measure State).real O
  linarith [measureReal_union_le (μ:=(ν:Measure State)) (E∪F∪H) O,
    measureReal_union_le (μ:=(ν:Measure State)) (E∪F) H,
    measureReal_union_le (μ:=(ν:Measure State)) E F]

#print axioms centerWindowBad_measurable
#print axioms centerWindowBad_bound
end KpzJumpAudit.FiniteLPP

namespace KpzJumpAudit.FiniteLPP
open Classical MeasureTheory Set LPP.Stationary LPP.Directional LPP.Shape LPP.Landscape

theorem centerWindowBad_good {N T i : ℕ} (hT : 0<T) (hTN : T≤N)
    (μ : Measure ℝᵒᵈ) (p b K κ z : ℝ) (hκ : 0<κ) (hz : 1≤z)
    (hW : 0<timeWidth T μ b (p-b) K)
    (hi : T≤ i)
    (hpad : i+preferredPos T μ b (p-b)+timeWidth T μ b (p-b) K+T≤N)
    (s : State) (hupdate : ∀ x,Update x s)
    (hgood : s∉centerWindowBad (i:=i) hTN (by omega) μ p b K κ z)
    (Z : ℕ→ℝ)
    (hZ : ∀ x : ℕ, |Z x|/timeScale T μ b (p-b)≤z+(κ/4)*|(x:ℝ)-i|/timeWidth T μ b (p-b) K) :
    ancestorWindowBound hTN μ b (p-b) K κ z hpad (fromStationary N s) Z := by
  let A := timeScale T μ b (p-b)
  let W := timeWidth T μ b (p-b) K
  let c := preferredPos T μ b (p-b)
  let E : Set State := {s | fromStationary N s∈normalizedTerminalStrip N T μ b (p-b) K κ i z}
  let F := directionalBarrierEvent p b (reflectedAt 0 i) (1,-1) W A (κ/4) z
  let H := ancestorPreferredBad N T i μ b (p-b) z hTN (by omega)
  let O : Set State := {s | z*A < centeredMax p b (reflectedAt T (i+c)) (1,-1) W s}
  change s∉E∪F∪H∪O at hgood
  have hE : s∉E := fun h=>hgood (Or.inl (Or.inl (Or.inl h)))
  have hF : s∉F := fun h=>hgood (Or.inl (Or.inl (Or.inr h)))
  have hH : s∉H := fun h=>hgood (Or.inl (Or.inr h))
  have hO : s∉O := fun h=>hgood (Or.inr h)
  exact ancestor_window_good hT hTN μ p b K κ z hκ hz hW (by omega) hpad s hupdate Z hE hF hZ
    (lt_of_not_ge hH).le (le_of_not_gt hO)

#print axioms centerWindowBad_good
end KpzJumpAudit.FiniteLPP
