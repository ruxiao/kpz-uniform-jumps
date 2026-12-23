import JumpAncestorActualRestriction
import JumpAncestorCountMeasurable
import JumpStationaryMean
import JumpAncestorIntegerSurvivalShift

noncomputable section
open Classical MeasureTheory Set LPP.Stationary
namespace KpzJumpAudit.FiniteLPP

/-- Exact one-terminal origin event law. This allows us to use the
confinement probability on the auxiliary recovering state and transfer
only the actual ancestor's location to the unrestricted iid model. -/
theorem ancestorOrigin_recovering_law (N n x i : ℕ) (b d : ℝ)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (ρ : Measure AncInput) [IsProbabilityMeasure ρ]
    (ν : ProbabilityMeasure State) (hν : RecoveringLaw (iidLaw μ) ν)
    (hn : n≤x) (hx : x≤N) (Y : Finset ℤ) :
    let P := ρ.prod (Measure.infinitePi (fun _ : ℕ×ℤ=>μ))
    ((ν:Measure State).prod ρ).real {s | (winnerOrigin (fun y=>s.2 y-s.2 i)
        (fromStationary N s.1) b d n x:ℤ)∈Y} =
      P.real {s | stateAncestor b d n s x∈Y} := by
  dsimp only
  let M := Measure.infinitePi (fun _ : Site N=>(μ:Measure ℝᵒᵈ))
  let P := ρ.prod (Measure.infinitePi (fun _ : ℕ×ℤ=>μ))
  let Q := (ν:Measure State).prod ρ
  let E : Set ((Site N→ℝᵒᵈ)×AncInput) := {s | (winnerOrigin (fun y=>s.2 y-s.2 i) s.1 b d n x:ℤ)∈Y}
  have hE : MeasurableSet E := by
    have hh : Measurable (fun s : (Site N→ℝᵒᵈ)×AncInput=>
        (winnerOrigin (fun y=>s.2 y-s.2 i) s.1 b d n x:ℤ)) :=
      (measurable_of_countable (fun y : ℕ=>(y:ℤ))).comp
        (winnerOrigin_measurable (fun s : (Site N→ℝᵒᵈ)×AncInput=>fun y=>s.2 y-s.2 i)
          Prod.fst b d (fun y=>((measurable_pi_apply (y:ℤ)).comp measurable_snd).sub
            ((measurable_pi_apply (i:ℤ)).comp measurable_snd))
          (fun v=>(measurable_pi_apply v).comp measurable_fst) n x)
    exact hh Y.finite_toSet.measurableSet
  let f := Prod.map (fromStationary N) (id:AncInput→AncInput)
  have hf : MeasurePreserving f Q (M.prod ρ) := (stationary_site_law N μ hν).prod (MeasurePreserving.id ρ)
  let g := Prod.map (restrictNoise N) (id:AncInput→AncInput) ∘ Prod.swap
  have hg : MeasurePreserving g P (M.prod ρ) :=
    ((restrictNoise_law N μ).prod (MeasurePreserving.id ρ)).comp
      (Measure.measurePreserving_swap (μ:=ρ) (ν:=Measure.infinitePi (fun _ : ℕ×ℤ=>μ)))
  have h₁ : Q.real (f ⁻¹' E)=(M.prod ρ).real E :=
    congrArg ENNReal.toReal (hf.measure_preimage hE.nullMeasurableSet)
  have h₂ : P.real (g ⁻¹' E)=(M.prod ρ).real E :=
    congrArg ENNReal.toReal (hg.measure_preimage hE.nullMeasurableSet)
  have hgE : g ⁻¹' E={s | stateAncestor b d n s x∈Y} := by
    ext s
    change (winnerOrigin (fun y=>s.1 y-s.1 i) (restrictNoise N s.2) b d n x:ℤ)∈Y ↔ _
    rw [actual_winner_restriction N n x s b d (s.1 i) hn hx]
    rfl
  calc
    _=(M.prod ρ).real E := h₁
    _=P.real (g ⁻¹' E) := h₂.symm
    _=_ := by rw [hgE]

#print axioms ancestorOrigin_recovering_law
end KpzJumpAudit.FiniteLPP
