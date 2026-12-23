import JumpActualGenericTiltData
import JumpTiltTraceOrder

noncomputable section
open Classical MeasureTheory Set Filter Topology LPP LPP.Shape LPP.Landscape LPP.Directional LPP.Stationary LPP.Profile
namespace KpzJumpAudit.FiniteLPP

/-- Under the actual common-weight fields, every surviving birth
in an ordered finite mesh has exactly one refined cell with the
same witnessing terminal and common trace. This does not impose
independence or preservation of the leftmost terminal. -/
theorem actual_surviving_birth_refinement {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (C : ℝ) (d : ℕ→ℝ) (f : ∀ j,ActualTiltData μ C (d j))
    (hdir : ∀ j l,j≤l→(f l).v≤(f j).v) :
    ∀ᵐ ω ∂iid μ,∀ (m k : ℕ),0<m→∀ t x : ℤ,
    let F := fun j t=> (f j).profile t ω
    (∀ n≤k,backTrace (F 0) n t x=backTrace (F m) n t x)→
    backTrace (F 0) (k+1) t x≠backTrace (F m) (k+1) t x→
    ∃! j : ℕ,j<m ∧
      (∀ n≤k,backTrace (F j) n t x=backTrace (F (j+1)) n t x) ∧
      backTrace (F j) (k+1) t x≠backTrace (F (j+1)) (k+1) t x := by
  have hp (j l : ℕ) :
      ∀ᵐ ω ∂iid μ,j≤l→∀ t i : ℤ,
        (f j).profile t ω (i+1)-(f j).profile t ω i≤
          (f l).profile t ω (i+1)-(f l).profile t ω i := by
    by_cases h : j≤l
    · exact (actual_tilt_data_pair (f j) (f l) (hdir j l h)).mono fun _ H _=>H
    · exact Filter.Eventually.of_forall fun _ H=>False.elim (h H)
  have H : ∀ᵐ ω ∂iid μ,∀ j l,j≤l→∀ t i : ℤ,
      (f j).profile t ω (i+1)-(f j).profile t ω i≤
        (f l).profile t ω (i+1)-(f l).profile t ω i := by
    rw [ae_all_iff]
    intro j
    rw [ae_all_iff]
    exact hp j
  filter_upwards [H] with ω Hω m k hm t x
  dsimp only
  intro hc hs
  apply surviving_birth_refinement m k hm (fun j t=>(f j).profile t ω) ?_ t x hc hs
  intro j l hj t i
  have HH := Hω j l hj t (i-1)
  rw [show i-1+1=i by omega] at HH
  exact HH

#print axioms actual_surviving_birth_refinement
end KpzJumpAudit.FiniteLPP
