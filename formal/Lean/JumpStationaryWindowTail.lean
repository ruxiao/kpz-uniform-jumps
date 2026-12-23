import JumpAncestorWindowProb

noncomputable section
open Classical MeasureTheory Set LPP.Stationary LPP.Directional
namespace KpzJumpAudit.FiniteLPP

/-- Actual stationary terminal window bound, using that very state's
initial profile in the winner recursion. No independence assumption
between stationary input and future is needed for this union bound. -/
theorem stationary_window_probability_bound {N T i : ℕ} (hT : 0<T) (hTN : T≤N)
    (μ : Measure ℝᵒᵈ) (p q K κ z : ℝ) (hκ : 0<κ) (hz : 1≤z)
    (hW : 0<timeWidth T μ q (p-q) K)
    (hi : T≤ i+preferredPos T μ q (p-q))
    (hpad : i+preferredPos T μ q (p-q)+timeWidth T μ q (p-q) K+T≤N)
    (ν : ProbabilityMeasure State) (hupdate : ∀ᵐ s ∂(ν:Measure State),∀ x,Update x s) :
    let A := timeScale T μ q (p-q)
    let W := timeWidth T μ q (p-q) K
    let c := preferredPos T μ q (p-q)
    let E : Set State := {s | fromStationary N s∈normalizedTerminalStrip N T μ q (p-q) K κ i z}
    let F := directionalBarrierEvent p q (reflectedAt 0 i) (1,-1) W A (κ/4) z
    let H := ancestorPreferredBad N T i μ q (p-q) z hTN (by omega)
    let O : Set State := {s | z*A < centeredMax p q (reflectedAt T (i+c)) (1,-1) W s}
    (ν:Measure State).real {s | ¬ancestorWindowBound hTN μ q (p-q) K κ z hpad
      (fromStationary N s) (pinnedStationaryInput p q i s)}≤
      (ν:Measure State).real E+(ν:Measure State).real F+(ν:Measure State).real H+(ν:Measure State).real O := by
  dsimp only
  let A := timeScale T μ q (p-q)
  let W := timeWidth T μ q (p-q) K
  let c := preferredPos T μ q (p-q)
  let E : Set State := {s | fromStationary N s∈normalizedTerminalStrip N T μ q (p-q) K κ i z}
  let F := directionalBarrierEvent p q (reflectedAt 0 i) (1,-1) W A (κ/4) z
  let H := ancestorPreferredBad N T i μ q (p-q) z hTN (by omega)
  let O : Set State := {s | z*A < centeredMax p q (reflectedAt T (i+c)) (1,-1) W s}
  let R : Set State := {s | ¬∀ x,Update x s}
  let badS := E∪F∪H∪O∪R
  have hR : (ν:Measure State).real R=0 := by
    have hr : (ν:Measure State) R=0 := ae_iff.mp hupdate
    rw [measureReal_def,hr,ENNReal.toReal_zero]
  have hin : {s | ¬ancestorWindowBound hTN μ q (p-q) K κ z hpad
      (fromStationary N s) (pinnedStationaryInput p q i s)}⊆badS := by
    intro s hb
    by_contra! hh
    have hE : s∉E := fun H=>hh (Or.inl (Or.inl (Or.inl (Or.inl H))))
    have hF : s∉F := fun H=>hh (Or.inl (Or.inl (Or.inl (Or.inr H))))
    have hH : s∉H := fun H=>hh (Or.inl (Or.inl (Or.inr H)))
    have hO : s∉O := fun H=>hh (Or.inl (Or.inr H))
    have hU : ∀ x,Update x s := by
      by_contra H
      exact hh (Or.inr H)
    have hpre : let a := Seg.make N 0 i T c (by omega) (by omega) (preferredPos_le T μ q (p-q));
        -z*A≤Seg.score a (fromStationary N s) q (p-q) := (lt_of_not_ge hH).le
    have hosc : centeredMax p q (reflectedAt T (i+c)) (1,-1) W s≤z*A := le_of_not_gt hO
    exact hb (ancestor_window_good hT hTN μ p q K κ z hκ hz hW hi hpad s hU _
      hE hF (pinnedStationaryInput_barrier p q (κ/4) A z W i s hF) hpre hosc)
  refine (measureReal_mono (μ:=(ν:Measure State)) hin).trans ?_
  unfold badS
  have h1 := measureReal_union_le (μ:=(ν:Measure State)) (E∪F∪H∪O) R
  have h2 := measureReal_union_le (μ:=(ν:Measure State)) (E∪F∪H) O
  have h3 := measureReal_union_le (μ:=(ν:Measure State)) (E∪F) H
  have h4 := measureReal_union_le (μ:=(ν:Measure State)) E F
  linarith only [h1,h2,h3,h4,hR]

#print axioms stationary_window_probability_bound
end KpzJumpAudit.FiniteLPP
