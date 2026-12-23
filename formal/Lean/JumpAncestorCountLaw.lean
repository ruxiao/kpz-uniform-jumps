import JumpAncestorIntegerCount
import JumpStationaryMean

noncomputable section
open Classical MeasureTheory Set LPP.Stationary
namespace KpzJumpAudit.FiniteLPP

/-- The actual finite array is the common measure-preserving marginal
of both the recovering-state construction and the unrestricted iid law.
The arbitrary input is independent in both products. -/
theorem ancestorCount_recovering_law (N n x w i k : ℕ) (b d : ℝ)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (ρ : Measure AncInput) [IsProbabilityMeasure ρ]
    (ν : ProbabilityMeasure State) (hν : RecoveringLaw (iidLaw μ) ν)
    (hρ : ∀ a : ℤ,MeasurePreserving (inputShift a) ρ ρ)
    (hn : n≤x) (hx : x+w≤N) :
    let P := ρ.prod (Measure.infinitePi (fun _ : ℕ×ℤ=>μ))
    ((ν:Measure State).prod ρ).real {s | k≤ancestorCount (fun y=>s.2 y-s.2 i)
        (fromStationary N s.1) b d n x w} =
      P.real {s | k ≤ integerAncestorCount b d n 0 w s} := by
  dsimp only
  let M := Measure.infinitePi (fun _ : Site N=>(μ:Measure ℝᵒᵈ))
  let P := ρ.prod (Measure.infinitePi (fun _ : ℕ×ℤ=>μ))
  let Q := (ν:Measure State).prod ρ
  let E : Set ((Site N→ℝᵒᵈ)×AncInput) := {s | k≤ancestorCount (fun y=>s.2 y-s.2 i) s.1 b d n x w}
  have hE : MeasurableSet E := by
    apply measurableSet_le measurable_const
    exact ancestorCount_measurable (fun s : (Site N→ℝᵒᵈ)×AncInput=>fun y=>s.2 y-s.2 i)
      Prod.fst b d (fun y=>((measurable_pi_apply (y:ℤ)).comp measurable_snd).sub
        ((measurable_pi_apply (i:ℤ)).comp measurable_snd))
      (fun v=>(measurable_pi_apply v).comp measurable_fst) n x w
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
  have hgE : g ⁻¹' E={s | k ≤ integerAncestorCount b d n x w s} := by
    ext s
    change k≤ancestorCount (fun y=>s.1 y-s.1 i) (restrictNoise N s.2) b d n x w ↔ _
    rw [finite_integer_ancestor_count N n x w s b d (s.1 i) hn hx]
    rfl
  let h := Prod.map (inputShift (x:ℤ)) (noiseShift (x:ℤ))
  have hh : MeasurePreserving h P P := (hρ x).prod (noiseShift_preserving μ x)
  let F : Set AncState := {s | k ≤ integerAncestorCount b d n 0 w s}
  have hF : MeasurableSet F := measurableSet_le measurable_const (integerAncestorCount_measurable b d n w)
  have heq : h ⁻¹' F={s | k ≤ integerAncestorCount b d n x w s} := by
    ext s
    change (k ≤ integerAncestorCount b d n 0 w (inputShift x s.1,noiseShift x s.2)) ↔ _
    rw [integerAncestorCount_shift]
    rfl
  have h₃ : P.real (h ⁻¹' F)=P.real F :=
    congrArg ENNReal.toReal (hh.measure_preimage hF.nullMeasurableSet)
  calc
    _=(M.prod ρ).real E := h₁
    _=P.real (g ⁻¹' E) := h₂.symm
    _=P.real (h ⁻¹' F) := by rw [hgE,heq]
    _=_ := h₃

#print axioms ancestorCount_recovering_law
end KpzJumpAudit.FiniteLPP
