import JumpAncestorIntegerMeasurable
import JumpAncestorMassProbability
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.InfinitePi

noncomputable section
open Classical MeasureTheory Set
namespace KpzJumpAudit

abbrev AncInput := ℤ→ℝ
abbrev AncNoise := (ℕ×ℤ)→ℝ
abbrev AncState := AncInput×AncNoise

def inputShift (a : ℤ) (Z : AncInput) : AncInput := fun x=>Z (x+a)-Z a
def noiseShift (a : ℤ) (ω : AncNoise) : AncNoise := fun v=>ω (v.1,v.2+a)
def stateAncestor (b d : ℝ) (n : ℕ) (s : AncState) (x : ℤ) :=
  intAncestor s.1 (fun t y=>s.2 (t,y)) b d n x

theorem noiseShift_preserving (μ : Measure ℝ) [IsProbabilityMeasure μ] (a : ℤ) :
    MeasurePreserving (noiseShift a)
      (Measure.infinitePi (fun _ : ℕ×ℤ=>μ)) (Measure.infinitePi (fun _ : ℕ×ℤ=>μ)) := by
  let f : ℕ×ℤ→ℕ×ℤ := fun v=>(v.1,v.2+a)
  have hf : Function.Injective f := by
    intro x y h
    change (x.1,x.2+a)=(y.1,y.2+a) at h
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
    exact Prod.ext h₁ (by omega)
  exact ⟨Measurable.of_eval fun _=>measurable_pi_apply _,Measure.map_infinitePi_infinitePi_of_inj hf⟩

theorem stateAncestor_measurable (b d : ℝ) (n : ℕ) (x : ℤ) :
    Measurable (fun s=>stateAncestor b d n s x) :=
  intAncestor_measurable (fun s : AncState=>s.1) (fun (s : AncState) t y=>s.2 (t,y)) b d
    (fun x=>(measurable_pi_apply x).comp measurable_fst)
    (fun t y=>(measurable_pi_apply (t,y)).comp measurable_snd) n x

theorem stateAncestor_shift (b d : ℝ) (n : ℕ) (s : AncState) (a x : ℤ) :
    stateAncestor b d n (inputShift a s.1,noiseShift a s.2) x+a=
      stateAncestor b d n s (x+a) :=
  intAncestor_shift s.1 (fun t y=>s.2 (t,y)) b d (s.1 a) a n x

/-- Actual iid future noise, independent stationary-increment input,
and tie-broken integer ancestry. The transport probabilities coincide
by the explicit shifts, not an auxiliary translation assumption on
the ancestry map. -/
theorem iid_ancestor_survival_eq_change (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (ρ : Measure AncInput) [IsProbabilityMeasure ρ]
    (hρ : ∀ a : ℤ,MeasurePreserving (inputShift a) ρ ρ) (b d : ℝ) (n : ℕ) :
    let P := ρ.prod (Measure.infinitePi (fun _ : ℕ×ℤ=>μ))
    P.real {s | ∃ x,stateAncestor b d n s x=0} =
      P.real {s | stateAncestor b d n s 0≠stateAncestor b d n s 1} := by
  dsimp only
  let P := ρ.prod (Measure.infinitePi (fun _ : ℕ×ℤ=>μ))
  let A := stateAncestor b d n
  apply ancestor_survival_probability P A n
  · intro s
    exact intAncestor_monotone _ _ _ _ _
  · intro s x
    exact intAncestor_bounds _ _ _ _ _ _
  · exact stateAncestor_measurable b d n
  · intro k hk
    let F : Set AncState := {s | A s 0=-(k:ℤ) ∧ -(k:ℤ)<A s 1}
    have hF : MeasurableSet F :=
      (measurableSet_eq_fun (stateAncestor_measurable b d n 0) measurable_const).inter
        (measurableSet_lt measurable_const (stateAncestor_measurable b d n 1))
    let f := Prod.map (inputShift (k:ℤ)) (noiseShift (k:ℤ))
    have hf : MeasurePreserving f P P := (hρ k).prod (noiseShift_preserving μ k)
    have hpre : f ⁻¹' F={s | A s k=0 ∧ 0<A s ((k:ℤ)+1)} := by
      ext s
      have H := stateAncestor_shift b d n s k 0
      have H' := stateAncestor_shift b d n s k 1
      rw [zero_add] at H
      rw [add_comm 1] at H'
      change (A (f s) 0=-(k:ℤ) ∧ -(k:ℤ)<A (f s) 1) ↔ A s k=0 ∧ 0<A s ((k:ℤ)+1)
      change A (f s) 0+k=A s k at H
      change A (f s) 1+k=A s ((k:ℤ)+1) at H'
      omega
    rw [←hpre]
    exact congrArg ENNReal.toReal (hf.measure_preimage hF.nullMeasurableSet)

#print axioms iid_ancestor_survival_eq_change
end KpzJumpAudit
