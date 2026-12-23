import JumpAncestorIntegerExpectation

noncomputable section
open Classical MeasureTheory Set
namespace KpzJumpAudit
open FiniteLPP

def positiveNoise (ω : AncNoise) : AncNoise :=
  fun u=>ω (u.1+1,u.2)

def liftPositiveNoise (ω : AncNoise) : ℕ→ℤ→ℝ :=
  fun t x=>ω (t-1,x)

def positiveAncestor (b d : ℝ) (n : ℕ) (s : AncState) (x : ℤ) :=
  intAncestor s.1 (liftPositiveNoise s.2) b d n x

theorem positiveNoise_preserving (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    MeasurePreserving positiveNoise (Measure.infinitePi (fun _ : ℕ×ℤ=>μ))
      (Measure.infinitePi (fun _ : ℕ×ℤ=>μ)) := by
  let f : ℕ×ℤ→ℕ×ℤ := fun u=>(u.1+1,u.2)
  have hf : Function.Injective f := by
    intro x y h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    change x.1+1=y.1+1 at h₁
    exact Prod.ext (by omega) h₂
  exact ⟨Measurable.of_eval fun _=>measurable_pi_apply _,Measure.map_infinitePi_infinitePi_of_inj hf⟩

theorem intValue_positiveNoise (Z : AncInput) (ω : AncNoise) (b d : ℝ) :
    ∀ n x,intValue Z (liftPositiveNoise (positiveNoise ω)) b d n x=
      intValue Z (fun t x=>ω (t,x)) b d n x := by
  intro n
  induction n with
  | zero => intro x;rfl
  | succ n ih =>
    intro x
    rw [intValue,intValue,ih,ih]
    simp [liftPositiveNoise,positiveNoise]

theorem positiveAncestor_eq (b d : ℝ) (s : AncState) :
    ∀ n x,positiveAncestor b d n (s.1,positiveNoise s.2) x=stateAncestor b d n s x := by
  unfold positiveAncestor stateAncestor
  dsimp only
  intro n
  induction n with
  | zero => intro x;rfl
  | succ n ih =>
    intro x
    rw [intAncestor,intAncestor,ih]
    unfold intParent
    rw [intValue_positiveNoise,intValue_positiveNoise]

theorem positiveAncestor_measurable (b d : ℝ) (n : ℕ) (x : ℤ) :
    Measurable (fun s=>positiveAncestor b d n s x) :=
  intAncestor_measurable (fun s : AncState=>s.1) (fun s=>liftPositiveNoise s.2) b d
    (fun i=>(measurable_pi_apply i).comp measurable_fst)
    (fun t i=>(measurable_pi_apply (t-1,i)).comp measurable_snd) n x

theorem positiveAncestor_survival_eq (μ : Measure ℝ) [IsProbabilityMeasure μ] (ρ : Measure AncInput) [IsProbabilityMeasure ρ]
    (hρ : ∀ a : ℤ,MeasurePreserving (inputShift a) ρ ρ) (b d : ℝ) (n : ℕ) :
    let P := ρ.prod (Measure.infinitePi (fun _ : ℕ×ℤ=>μ))
    P.real {s | positiveAncestor b d n s 0≠positiveAncestor b d n s 1} =
      iidSurvivalRate μ ρ b d n := by
  dsimp only
  let P := ρ.prod (Measure.infinitePi (fun _ : ℕ×ℤ=>μ))
  let f : AncState→AncState := Prod.map id positiveNoise
  have hf : MeasurePreserving f P P := (MeasurePreserving.id ρ).prod (positiveNoise_preserving μ)
  let E : Set AncState := {s | positiveAncestor b d n s 0≠positiveAncestor b d n s 1}
  have hE : MeasurableSet E := (measurableSet_eq_fun (positiveAncestor_measurable b d n 0)
    (positiveAncestor_measurable b d n 1)).compl
  have he : f ⁻¹' E={s | stateAncestor b d n s 0≠stateAncestor b d n s 1} := by
    ext s
    change (positiveAncestor b d n (s.1,positiveNoise s.2) 0≠positiveAncestor b d n (s.1,positiveNoise s.2) 1) ↔ (stateAncestor b d n s 0≠stateAncestor b d n s 1)
    rw [positiveAncestor_eq,positiveAncestor_eq]
  have H := iid_ancestor_survival_eq_change μ ρ hρ b d n
  change iidSurvivalRate μ ρ b d n = P.real {s | stateAncestor b d n s 0≠stateAncestor b d n s 1} at H
  rw [H,←he]
  exact (congrArg ENNReal.toReal (hf.measure_preimage hE.nullMeasurableSet)).symm

#print axioms positiveAncestor_eq
#print axioms positiveAncestor_survival_eq
end KpzJumpAudit
